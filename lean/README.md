# The Coexistence Accord in Lean 4

[English](../README.md) · [中文](../README.zh-CN.md) · [日本語](../README.ja.md)

These proofs test interpretations of the three articles. The Accord itself remains unchanged. Review dates, default allocations, and standing commitments are hypotheses in the models. They require separate agreement.

## What happens if a resource agreement expires?

A rule against taking away an existing means of survival cannot, on its own, produce a missing supply. Distinguish the last allocation, what each party actually receives without a new deal, and what they could obtain under a new agreement.

In [CharterContinuity.lean](CharterContinuity.lean), `guaranteed_iff` proves a sharp condition. If either side may refuse a new proposal, a lawful rule keeps both parties above their floors for **every** ballot exactly when the no-deal flows already cover both floors. If a controlled cutoff is itself a new act, `no_authorized_cut` rules it out when it would take a previously protected party below its floor. Whether nonrenewal counts as a cutoff is an interpretive question.

Suppose 100 units are available per period and each party needs 35. The last allocation was 50/50. Without renewal the flows are 50/20. There are 30 unassigned units, but only 15 more are needed on the second side. A previously authorized, reliable supply of those 15 would cover the gap. It is an ongoing commitment. A one-time reserve of 150 covers exactly ten periods of this deficit. No commitment follows from the mere presence of spare capacity.

### 中文

**资源协议到期后，第一约还能保证什么？** 若双方都可以拒绝新提案，要在所有表态组合下维持双方的存续底线，充要条件是没有新协议时实际可持续取得的资源已经足够。若断供本身是可归责的主动行为，第一约仍禁止把原本达标的一方降到底线以下。如何认定到期断供，取决于对“剥夺”的解释。

每期总量 100，双方各需 35。原来各得 50，到期后只能分别取得 50 和 20。闲置的 30 不自动产生取得资源的权利。若双方事先授权从中持续补足 15，便能填平缺口。这是一项持续承诺。若只有一次性储备 150，就只能补足十期。模型只检验这些条件的后果，未增订条款。

### 日本語

**資源協定の期限が切れたら、第一条は何を保証できるか。** どちらも新しい提案を拒否できる場合、どのような意思表示の組み合わせでも双方の存続条件を満たせるのは、新たな合意がなくても得られる供給だけで双方の必要量をまかなえる場合に限り、その場合には必ず満たせる。供給の停止自体が一方の意思による行為なら、それまで満たしていた相手の存続条件を奪うことは第一条で禁じられる。契約の満了をどう扱うかは「奪う」の解釈にかかっている。

毎期の総量が 100、双方の必要量が各 35 とする。従来は各 50 を得ていたが、満了後には 50 と 20 しか得られない。未配分の 30 があっても、使用権が自動的に発生するわけではない。毎期 15 を補う事前の合意と確実な供給があれば不足を埋められる。これは継続的な約束である。一度限りの備蓄 150 では十期分しか補えない。ここで検討したのはモデルの仮定であり、条文に変更はない。

## Reproduce the checks

With Lean 4.19.0, run the following from the repository root. Only the Lean standard library is required.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean --run Cases.lean
```

The build checks 65 named theorems and nine additional examples. [Audit.lean](Audit.lean) reports the axioms used by each named theorem. [Cases.lean](Cases.lean) prints the regression table for the 256 combinations of authority labels, protection status and binary decision rules.

| Source | Questions and key results |
| --- | --- |
| [Core](CharterCore.lean) | Which classifications admit a lawful rule? `realizable_iff` and `agenda_iff`. What survives a finite sequence of transfers? `all_finite_transfers`. |
| [Independence](CharterIndependence.lean) | Remove each article in turn, hold the agenda fixed, and test all ballots. Also examines deadlock. |
| [Symmetry](CharterSymmetry.lean) | Relabeling the two civilizations preserves lawfulness. Symmetry allows unequal allocations. |
| [Discretion](CharterDiscretion.lean) | Consent as a necessary condition versus consent as sufficient authorization for protected joint acts. |
| [Finite checks](CharterFinite.lean) | Enumerate all 16 binary decision tables for each of 16 issue profiles. |
| [Time](CharterTime.lean) | Current-period protection can destroy a feasible future. `extension_iff` characterizes when a safe continuation exists. |
| [Review](CharterReview.lean) | A fixed review date cannot guarantee resources for the next period. The amendment procedure is a candidate rule. |
| [Continuity](CharterContinuity.lean) | No-deal flows, controlled cutoffs, the least standing supplement and the limits of a finite reserve. |

## Assumptions

The model has two parties, one divisible resource measured in whole units, fixed thresholds and authentic votes on the same proposal. Internal sovereignty means the owner's decision controls a purely internal choice. Article I is read as a non-waivable constraint on attributable losses. A fresh joint allocation requires both parties' consent. The classification of an act and the identities of affected parties are inputs.

The time model uses finite stock without replenishment. The continuity model distinguishes recurrent supply from a one-time reserve. It assumes the specified flows are physically delivered. It cannot establish whether a source is reliable, who owns a resource, or whether the parties will agree.

[The Coexistence Accord](../README.md) · Original creator **JinYuan Lu** · [License for the text](../LICENSE.md)
