# Releasing a GHC TypeLits plugin

- Run **Actions → Open release PR** on `master` and enter the version without `v`.
- Review the public Hackage candidate and Haddocks. Merge the PR once CI passes.
- In the `master` CI run, choose **Review deployments → hackage → Approve and deploy**.

## Changelog entries

For user-visible changes, run `nix develop`, then [`qlog entry`](https://github.com/QBayLogic/qlog). Commit the new file in `changelog/entries/` with your PR. Check entries with `qlog check --all`. A release needs at least one entry. The workflow collects them into `CHANGELOG.md`. Keep the latest heading in sync with the Cabal version and put unreleased changes in qlog entries.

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
