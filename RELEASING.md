# Releasing a GHC TypeLits plugin

## Changelog entries

For each user-visible change, run `qlog entry` and commit the new Markdown file in `changelog/entries/` with your PR. [QBayLogic's qlog](https://github.com/QBayLogic/qlog) groups entries by category and adds issue and PR links. The release workflow maintains `CHANGELOG.md`.

Run `nix develop` to get the same qlog as CI, or run `nix run .#qlog -- entry` without the development shell. You can also write an entry by hand, for example `changelog/entries/fix-regression.md` with the following content.

```markdown
---
issues: [42]
---
# FIXED
Fixed a regression in the solver.
```

Replace `42` with the issue number, use `prs: [123]` for a pull request, or use `no-links: true` when neither applies. Run `qlog check --all` to validate entries locally. CI runs the same check without needing a GitHub token. A PR can have no entries, but a release needs at least one.

## Release from GitHub Actions

1. Select **Actions → Prepare release → Run workflow** on `master`. Enter a higher Cabal version without the `v` prefix. Leave `open_pr` unchecked for a patch only. Check it to build and test the package, upload a **public Hackage candidate** with Haddocks and open a release PR.
2. Follow **Inspect the Hackage candidate and Haddocks** in the PR. Review the rendered package page, changelog and API docs. Leave Hackage's own publish button alone so CI can coordinate the upload, tag and GitHub release.
3. Check the collected qlog entries, Cabal version and `.github/release-version` together. The release PR checks that its source archive matches the candidate. Once **All jobs finished** passes, merge with a merge commit or squash.
4. Open the CI run for the merged commit on `master`. Choose [**Review deployments → hackage → Approve and deploy**](https://docs.github.com/en/actions/how-tos/deploy/configure-and-manage-deployments/review-deployments). CI compares the tested source archive with the candidate again, publishes it and the freshly built Haddocks, then creates the `vVERSION` tag and GitHub release at that commit.

The default preview writes only a workflow artifact. Pull requests, tag creation, version-only edits and manual CI runs cannot publish. A release requires a change to the marker and a matching version increase in the same commit on the upstream `master` branch. Do not delete the marker after release.

For a CLI preview, run `gh workflow run prepare-release.yml --ref master -f version=VERSION`. Add `-F open_pr=true` to upload the candidate and open a PR.

## One-time setup per upstream repository

- Run the preview and CI before enabling publication. Use **All jobs finished** for branch protection. The generated GHC matrix runs under the new CI workflow, so replace any obsolete required job names.
- Restrict the `release-pr` environment to `master` and add a separate `HACKAGE_CANDIDATE_TOKEN` environment secret. Treat it as a maintainer credential capable of publishing. Only the trusted preparation workflow receives it, after the build job finishes. PR jobs never receive Hackage credentials.
- Allow GitHub Actions to create pull requests if using the default token. A maintainer may need to approve CI on these PRs. For automatic PR checks, supply a repository-scoped `RELEASE_PR_TOKEN` with contents and pull requests write access in the `release-pr` environment, restricted to `master`. See [GitHub's token trigger rules](https://docs.github.com/en/actions/concepts/security/github_token#when-github_token-triggers-workflow-runs).
- Protect `master` and configure the [hackage environment](https://docs.github.com/en/actions/reference/workflows-and-actions/deployments-and-environments) with required reviewers and deployment access limited to `master`. Put `HACKAGE_TOKEN` there as an environment secret for an account authorized to maintain this package. Keep it out of repository and organization secrets.
- Set the repository Actions variable `HACKAGE_PUBLISH` to `true` only after configuring required reviewers. They provide the manual approval step. With the variable disabled, preparation can still upload candidates but merged CI stops after packaging. Permit the final job to create tags and releases with its built-in token.

## Retry a failed release

CI gives each `cabal upload` three attempts, with a 90-second timeout per attempt. After a failure it waits 5 seconds before the first retry and 15 seconds before the second. Before resending an archive, it checks Hackage. Matching content counts as success, including after the last attempt. Only a missing archive is retried. A documentation retry never resends the source.

For an interrupted **Prepare release**, rerun only the failed job to reuse the saved patch and archives. If the source changes, prepare a new candidate before merging. Use a new version or retire the stale candidate and release branch after review. The workflow refuses to replace conflicting files.

Choose **Re-run failed jobs** on the original CI run. The build retains the archives and their SHA-256 checksums for 30 days. The publisher checks the build's checksum and compares any existing [Hackage files](https://hackage.haskell.org/api) with the retained bundle. It skips matching uploads and stops on conflicting files, unexpected server responses or a tag at another commit. If only GitHub release creation failed, rerun that job. If the bundle expired or Hackage differs, inspect the remote state before taking further action. Never move a published tag.

## Local checks

Inside `nix develop`, preview the proposed changelog section without modifying files. Once the entries are committed, add `--write` to update the release files and remove collected entries locally.

```sh
python3 .github/scripts/release.py prepare VERSION
```

CI builds the release archives with GHC 9.8.4 and Cabal 3.14.2.0. To reproduce it locally, update the Cabal index and run the following in Bash with the version in the working tree.

```bash
package=$(basename ./*.cabal .cabal)
version=$(awk '/^version:/ {print $2}' "$package.cabal")
bash .github/scripts/package.sh "$package" "$version" "$(mktemp -d)/bundle"
```

For changes to `tested-with`, use the haskell-ci version recorded in the generated file and run `bash .github/scripts/regenerate-ci.sh`. This preserves the reusable workflow trigger. CI compares the actual GHC matrix with the Cabal declaration.
