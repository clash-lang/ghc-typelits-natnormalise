# Releasing a GHC TypeLits plugin

1. On `master`, run **Actions → Open release PR** and enter a higher version without the `v`. This uploads a **public Hackage candidate** with Haddocks and opens the PR.
2. Follow the candidate link in the PR and review the package, changelog and Haddocks. CI compares the PR’s source archive to the tested candidate. Merge once **All jobs finished** passes.
3. In the merged commit’s CI run, choose **Review deployments → hackage → Approve and deploy**. Leave the publish button on Hackage alone. CI verifies the rebuilt source against the candidate, publishes it and the new docs, then tags the commit and creates the GitHub release.

CI recognizes a release when the Cabal version increases and the changelog changes with it. Publication requires a matching candidate and approval on upstream `master`.

## Changelog entries

For user-visible changes, run `nix develop`, then [`qlog entry`](https://github.com/QBayLogic/qlog). Commit the new file in `changelog/entries/` with your PR. Check entries with `qlog check --all`. A release needs at least one entry. The workflow collects them into `CHANGELOG.md`.

## One-time setup

Protect `master` with **All jobs finished**. Restrict both GitHub environments to `master` and store the Hackage maintainer tokens as separate environment secrets.

| Environment | Setup |
| --- | --- |
| `release-pr` | Add `HACKAGE_CANDIDATE_TOKEN`. Treat it as a publishing credential. For automatic PR checks, add `RELEASE_PR_TOKEN` with repository contents and pull requests write access. Otherwise allow GitHub Actions to create PRs and [approve CI if prompted](https://docs.github.com/en/actions/concepts/security/github_token#when-github_token-triggers-workflow-runs). |
| `hackage` | Configure required reviewers for the [approval step](https://docs.github.com/en/actions/how-tos/deploy/configure-and-manage-deployments/review-deployments) and add `HACKAGE_TOKEN`. |

After reviewers are in place, set the repository variable `HACKAGE_PUBLISH=true` and allow Actions to create tags and releases. Until then, you can still prepare candidates.

## Recovery

Each Cabal upload gets up to three attempts with a 90-second timeout and waits of 5 and 15 seconds. CI retries transient errors when checking Hackage, skips identical uploads and resends only missing files.

Choose **Re-run failed jobs** on the original run to reuse its archives. CI retains the merged build for 30 days.

If the source changed, prepare a new candidate before merging. Use a new version or review and retire the stale candidate and branch first. Inspect conflicting tags or expired artifacts manually. Never move a published tag.

## Local checks

- Preview notes without uploading anything with `nix develop -c qlog collect --version VERSION`.
- Run `cabal update` inside `nix develop`, then `bash .github/scripts/package.sh bundle` to test the unpacked source and build Haddocks in a fresh output directory.
- When changing `tested-with`, run `bash .github/scripts/regenerate-ci.sh` with the haskell-ci version recorded in the generated file. CI runs on PRs and pushes to `master`. Run it manually to check another branch.
