# Verification progress

**English** · [中文](PROGRESS.zh-CN.md) · [日本語](PROGRESS.ja.md)　|　[Back to the Accord](README.md)

24 December 2026 · [Proof snapshot 869d818](https://github.com/jinyuanlu/the-coexistence-accord/tree/869d8183346da913b0f407074359a96567597394/lean)

**Keep all three articles for now.** In the current model, each protects something the other two leave open. A decision rule satisfying all three exists when the assignment of authority is compatible with the survival constraints. We still need grounds for assigning that authority in a concrete case. This report leaves the text unchanged.

## What does each article protect?

| Article | What would the other two allow on their own? | Limit of the guarantee |
| --- | --- | --- |
| Existence | Both parties agree to change a 50/50 allocation to 80/20, pushing one below its floor of 35. | The model assumes consent cannot waive protection against attributable deprivation. It assigns no duty to repair an existing deficit. |
| Sovereignty | One civilization needs the other's approval to reorganize its own institutions. | A civilization free to choose its future can still lose the skills to operate independently. |
| Mutual Consent | One party decides how to use all the shared surplus while preserving both survival shares. | When either can refuse, negotiations can stall indefinitely. |

[Counterexamples for each article](lean/CharterIndependence.lean) · [Conditions for consistency](lean/CharterCore.lean)

## Supply over time, bargaining and jurisdiction

**Both can meet their floors today and run short tomorrow.** With a stock of 140 and a need of 35 each per period, both can last two periods. Spending 65 and 35 in the first period passes the immediate test but leaves only 40 for the next. [Two-period counterexample](lean/CharterTime.lean)

1. **A deadline cannot supply missing resources.** Suppose continued service would suffice. The provider can be free to leave permanently from a specified date while both floors remain guaranteed exactly when other sources suffice in every period from that date. Even certain eventual recovery can come one period too late for any fixed deadline. [Exit](lean/CharterExit.lean)
2. **The same veto can have a different price.** A party offered 50 can get 60 by taking over the plant or only 40 elsewhere if it has lost the crew. Its preferred vote reverses. Beneficiaries can choose to share the cost of retaining the crew. What they sustain depends on payoffs and how commitments work. [Bargaining](lean/CharterBargaining.lean) · [Voluntary funding](lean/CharterMaintenance.lean)
3. **A decision can sometimes precede a ruling on authority.** Suppose Article I permits using some power. Is it under human control or shared? Both interpretations allow the use if both parties agree. If humans favor it and AI objects, approval can violate III and rejection can violate II. Requiring fresh higher authorization for every ruling leaves no finite justification even with unanimous votes at every level. [Jurisdiction](lean/CharterJurisdiction.lean)

## What remains open?

If delay itself will cut the power, who may act before the deadline, and how? Prior mandates, alternative sources and the meaning of deprivation all matter. The proofs give neither party default authority and leave open whether another principle could be necessary.

[Reproduce the checks with Lean 4.19.0](lean/README.md#reproduce-the-checks) · 125 named theorems · 23 additional examples · 256 decision combinations. The combinations cover a finite set of binary decision tables. Each theorem has its own assumptions.
