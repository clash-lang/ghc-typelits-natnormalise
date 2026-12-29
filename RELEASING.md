# Releasing a GHC TypeLits plugin

- Run **Actions → Open release PR** on `master` and enter the next version without `v`.
- Review the public Hackage candidate and Haddocks. Merge the PR once CI passes.
- In the `master` CI run, choose **Review deployments → hackage → Approve and deploy**.

## Changelog entries

Run `nix develop`, then [`qlog entry`](https://github.com/QBayLogic/qlog). Commit the new file in `changelog/entries/` with your PR. Check entries with `qlog check --all`. A new release needs at least one entry.

The workflow collects entries into `CHANGELOG.md` and increments the Cabal version. From `0.8.4`, choose `0.8.5` for a minor release or `0.9.0` for a major release.

## One-time setup

- Protect `master` with **Require branches to be up to date before merging**. Require **Release checks**, **All jobs finished** and all nine compiler jobs, including **Haskell-CI - Linux - ghc-9.2.8**.
- Restrict both GitHub environments to `master`. Store the Hackage maintainer tokens as separate environment secrets.

| Environment | Setup |
| --- | --- |
| `release-pr` | Add `HACKAGE_CANDIDATE_TOKEN`. Treat it as a publishing credential. For automatic PR checks, add `RELEASE_PR_TOKEN` with repository contents and pull requests write access. Otherwise allow GitHub Actions to create PRs and [approve CI if prompted](https://docs.github.com/en/actions/concepts/security/github_token#when-github_token-triggers-workflow-runs). |
| `hackage` | Configure required reviewers for the [approval step](https://docs.github.com/en/actions/how-tos/deploy/configure-and-manage-deployments/review-deployments) and add `HACKAGE_TOKEN`. |

After reviewers are in place, set the repository variable `HACKAGE_PUBLISH=true` and allow Actions to create tags and releases. Until then, you can still prepare candidates.

## Refresh or recover a release

- **PR still open** — Land fixes on `master`. Run **Open release PR** again with the same version. It replaces the candidate and Haddocks and updates the existing PR. The workflow rebuilds its own `release/vVERSION` branch and stops if someone committed manual edits there.
- **Already on master, still unpublished** — Run **Open release PR** with the current version. It keeps the existing notes and date, refreshes the candidate, and runs CI on that commit. Review the candidate link in the run summary, then approve the `hackage` deployment in that run.
- **Upload or tagging interrupted** — Choose **Re-run failed jobs** on the original run. CI retains the merged build for 30 days. It skips matching published files, compares Haddocks by file contents and stops on conflicting published files or tags.

Each Cabal upload gets up to three attempts with a 90-second timeout and waits of 5 and 15 seconds. CI checks Hackage before resending. The published source must match the candidate byte for byte. CI builds the final Haddocks from the merged commit.

## Local checks

- Preview notes with `nix develop -c qlog collect --version VERSION`.
- Run `cabal update` inside `nix develop`, then `bash .github/scripts/package.sh bundle` to test the unpacked source and build Haddocks in a fresh output directory.
- After changing `tested-with`, run `python3 .github/scripts/regenerate-ci.py` with the haskell-ci version recorded in the workflow. CI runs `python3 .github/scripts/regenerate-ci.py --check` on every PR and push to `master`.
