# Heavy build record: `BBPHeavyCerts` at commit 3a8d508

Manual `lake build BBPHeavyCerts`, run on Brian's MacBookPro. This folder records the result.
No Lean files or other math content in this repository are changed by this record.

## Source

- Source: the private repository `metasecdev/irrational-gap-mobius` (named here in words, not linked), commit
  `3a8d508e4d8981eacd0efe7c1d9b6370e71f97c1` (main after PR #35 was merged).
- Clone used: `~/igm-build/heavy-rec/main-3a8d508` on the MacBookPro.
- Library `BBPHeavyCerts` (lakefile.lean) has roots `Thoughts.Proved.BBPDigitsUnconditionalExt3099`,
  `...Ext5899`, `...Ext8299`, `...Ext10000`. It is not a default target; CI does not build it.
  The run script also built `Thoughts.Proved.BBPDigitsUnconditionalExt2000` first.

## Machine and toolchain

- Machine: MacBookPro, Intel Core i9-9980HK, 8 physical cores / 16 logical CPUs, 64 GB RAM, macOS (Darwin 25.6.0, x86_64).
- Lean: `Lean (version 4.29.0-rc8, x86_64-apple-darwin24.6.0, commit 513160ea59dfd60defec325636bbc5215a8a6e7e, Release)`
- Lake: `Lake version 5.0.0-src+513160e (Lean version 4.29.0-rc8)`
- Priority: the rerun was started detached (`setsid` via perl, since macOS has no `setsid`) under `nice -n 19`.
  Targets were built one after another, never in parallel across targets.

## Rerun (finished, exit code 0)

- Start: 2026-12-08 11:09:59 ET
- End: 2026-12-09 16:32:36 ET
- `heavy_exit.txt`: `0`; log line `BUILD_EXIT: 0`
- The log has no `error` lines and no `sorry`, `native_decide` or `Lean.ofReduceBool` lines.
  The warnings in the log are linter warnings only (unused variables, unused simp arguments, and similar).

The intermediate log lines carry a clock time only, not a date. The dates below for the ends of the
Ext5899 and Ext8299 targets come from the modification times of the built `.olean` files.

| Target | Started (ET) | Finished (ET) | Exit | "Build completed successfully" |
|---|---|---|---|---|
| `Thoughts.Proved.BBPDigitsUnconditionalExt2000` | 2026-12-08 11:09:59 | 2026-12-08 11:10:11 | 0 | 8266 jobs (oleans reused from Dec 2) |
| `Thoughts.Proved.BBPDigitsUnconditionalExt3099` | 2026-12-08 11:10:11 | 2026-12-08 11:10:17 | 0 | 8272 jobs (oleans reused from Dec 2) |
| `Thoughts.Proved.BBPDigitsUnconditionalExt5899` | 2026-12-08 11:10:17 | 2026-12-08 15:13:44 | 0 | 8300 jobs |
| `Thoughts.Proved.BBPDigitsUnconditionalExt8299` | 2026-12-08 15:13:44 | 2026-12-09 15:28:48 | 0 | 8324 jobs |
| `Thoughts.Proved.BBPDigitsUnconditionalExt10000` | 2026-12-09 15:28:48 | 2026-12-09 16:32:29 | 0 | 8369 jobs |
| `BBPHeavyCerts` | 2026-12-09 16:32:29 | 2026-12-09 16:32:36 | 0 | 8375 jobs |

## `#print axioms` output (verbatim from the rerun log)

Each of these lines appears twice in the log: once when its own target was built, and once when
`BBPHeavyCerts` replayed it. The text is the same each time.

```
info: Thoughts/Proved/BBPDigitsUnconditionalExt3099.lean:21:0: 'FinitistProved.BBPSpigotDigitCorrect_of_le_3099_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Thoughts/Proved/BBPDigitsUnconditionalExt5899.lean:21:0: 'FinitistProved.BBPSpigotDigitCorrect_of_le_5899_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Thoughts/Proved/BBPDigitsUnconditionalExt8299.lean:21:0: 'FinitistProved.BBPSpigotDigitCorrect_of_le_8299_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Thoughts/Proved/BBPDigitsUnconditionalExt10000.lean:20:0: 'FinitistProved.BBPSpigotDigitCorrect_of_le_10000_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

`BBPDigitsUnconditionalExt2000.lean` has no `#print axioms` command, so the log has no axiom line for it.
The axioms listed are only `propext`, `Classical.choice` and `Quot.sound`.

## What the checked theorems state

For each bound N in {3099, 5899, 8299, 10000}, the theorem
`BBPSpigotDigitCorrect_of_le_N_unconditional` states: for every n ≤ N, `BBPSpigotDigitCorrect n`
(the capped BBP spigot certificate gives the correct hex digit of π at position n).
In particular, for every n ≤ 10000 the capped BBP spigot certificate gives the correct hex digit.
This is a statement about the explicit finite range n ≤ 10000 only. It says nothing about n > 10000,
which stays unchecked by this build, and nothing about the statement for all n.

## First run (Dec 2, did not finish)

- Log: `heavy_build_3a8d508.log`, sha256 `94f00596fcd607e29feafe6d0654d7386dd398f091d0e166c876bb1f85a5ddd1`.
- Start: 2026-12-02 15:39:13 ET. The log was last written at 2026-12-02 16:38:41 ET.
- Ext2000 and Ext3099 exited 0. The Ext5899 target started at 16:38:19 ET, and the log stops while its
  dependencies were being replayed. There is no Lean error line, and no exit file was written.
- Ext8299, Ext10000 and `BBPHeavyCerts` were not started in that run.
- The rerun above started on Dec 8 in the same clone and reused the Ext2000 and Ext3099 oleans from Dec 2.

## Files

- `heavy_build_3a8d508_rerun.log`: full log of the rerun (Dec 8–9).
- `heavy_build_3a8d508.log`: full log of the first run (Dec 2).
- `SHA256SUMS`: sha256 of every file in this folder except itself.

Scrub check: both logs were searched for tokens, keys, passwords, email addresses and IP addresses.
Nothing was found. The only paths are home-directory paths under `/Users/WOP`.
