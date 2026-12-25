# Prove2Me mission `188e5290-fddd-4507-a0bb-7525e73d8c52`

**Carmichael numbers in short intervals and in residue classes under GRH**

- Mission: `188e5290-fddd-4507-a0bb-7525e73d8c52` (proposal `312b75e6-2274-4001-957f-56a50c43a70b`).
- Paper: [`papers/2026-carmichael-short-intervals/`](../../papers/2026-carmichael-short-intervals/).
- `submitted/`: the accepted solution files, byte for byte as Prove2Me returns them, of every mission item
  and private helper theorem of this namespace whose proof is used here.
- `statements/`: each theorem's published module (preamble, blank line, `formal_statement`).
- `definitions/`: the mission's own definition bundles.
- `manifest.json`: ids, verdicts, dates, authors and group of each item.

Groups: **H** = GRH as hypothesis only; **U** = unconditional; **G** = the closure contains the platform's
proof of GRH (`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`): Prove2Me shortcut only, nothing of that
closure is vendored; **O** = Open on Prove2Me.

| Statement | Lean name | Group | Prove2Me | Submission used |
|---|---|---|---|---|
| Lemma 1.5 | `CarmichaelShort.korselt_lemma` | U | [978554e8](https://prove2.me/theorems/978554e8-1656-5a76-9073-e81c89c11fee) | `79cc88ad-f290-4739-81d5-0581767a9e23` |
| Bridge | `CarmichaelShort.carmichael_iff_one_one` | U | [0a7cd7d6](https://prove2.me/theorems/0a7cd7d6-6492-5ff1-9ab1-f88644c34eed) | `d859ad97-a51f-4aec-aa41-ee4ab879247b` |
| Lichtman, Theorem 1.1 | `ABCarmichael.lichtman_theorem_1_1` | G | [714ace9c](https://prove2.me/theorems/714ace9c-92c3-5bba-b4ad-d7f7695629d7) | `4895c011-822c-43dc-99a6-176980b528f9` |
| Lemma 1.6 | `CarmichaelShort.supply_lichtman` | G | [29d6fcbc](https://prove2.me/theorems/29d6fcbc-3215-5da6-ad2c-6ba2a4fa0f2a) | `da80ff94-1c83-4d00-b813-d885ff8fa4ef` |
| Bridge | `CarmichaelShort.supplyOne_to_supply` | U | [be71ec75](https://prove2.me/theorems/be71ec75-f112-5dbb-9435-af9144b5da5a) | `81201131-2189-4cbd-9859-97af2353d39d` |
| Lemma 2.1 | `CarmichaelShort.borel_caratheodory_deriv` | U | [0d495850](https://prove2.me/theorems/0d495850-780e-5600-9ab6-e80f38e48f56) | `b863c7fc-01e4-46a8-9a94-fcd3d0971d02` |
| Lemma 3.1 | `ABCarmichael.grh_prime_sum` | H | [1a54d1ee](https://prove2.me/theorems/1a54d1ee-c1f9-53ea-9031-a65697c5626f) | `a05bb3ee-d3ce-48cc-b9b1-84ebedb174df` |
| Lemma 2.2 | `CarmichaelShort.grh_prime_sum_twisted` | H | [e52614f9](https://prove2.me/theorems/e52614f9-3836-508b-a10d-c1bec67c1645) | `eb103b0a-0ac1-469f-b0c1-45581494ef7f` |
| Lemma 3.1 | `CarmichaelShort.few_exceptional_cells` | H | [d3e65c7e](https://prove2.me/theorems/d3e65c7e-56c0-5a7f-b9ff-7dbe99434515) | `cf95a4c0-0e42-4241-adfc-e0a468d3acf2` |
| Lemma 3.2 | `CarmichaelShort.correction_primes` | H | [7039e4f0](https://prove2.me/theorems/7039e4f0-59e5-5a88-bfaf-31381db9dcee) | `c6f37dd6-b006-488a-9b60-af28d0924eec` |
| Lemma 4.1 | `CarmichaelShort.weight_lemma` | U | [abf7b45a](https://prove2.me/theorems/abf7b45a-39ed-5c67-b73a-afb5c9530c8d) | `70c37f0c-8fbd-427a-9247-58a87d95851c` |
| (4.1) | `CarmichaelShort.brun_titchmarsh_interval` | O | [a8f0ba10](https://prove2.me/theorems/a8f0ba10-63de-5ea9-bd7f-17d7310728fc) | - |
| Lemma 4.2 | `CarmichaelShort.spread_lemma` | U | [6eb28791](https://prove2.me/theorems/6eb28791-ef1e-58ed-82b4-db8b1701af12) | `fd87f8c1-2761-425f-b618-a1814e8ab111` |
| Lemma 4.3 | `CarmichaelShort.local_limit` | U | [73c46099](https://prove2.me/theorems/73c46099-e39f-5a85-a886-4b762783ee75) | `da424cab-9904-4022-82f9-cb54de7ba03d` |
| Lemma 5.1 | `CarmichaelShort.exact_moment` | U | [8d623fe5](https://prove2.me/theorems/8d623fe5-b466-5e71-81e4-115b9c9a0169) | `a71b2b4a-f5b0-4b90-956f-79165a1c3f25` |
| Proposition 5.2 | `CarmichaelShort.tuples_prescribed_product` | U | [1128b439](https://prove2.me/theorems/1128b439-e92b-5add-8b17-ccb16299b1de) | `10c66c55-68ab-4200-91a6-8dc604212991` |
| Theorem 1.1 | `CarmichaelShort.short_intervals` | G | [f518d8b2](https://prove2.me/theorems/f518d8b2-7c68-5361-b5de-5b7366035350) | `119e9a32-dd6b-4f05-acf4-5e4002e755b6` |
| Theorem 1.2 | `CarmichaelShort.least_in_class` | H | [6a8ea3ac](https://prove2.me/theorems/6a8ea3ac-efbf-5dc4-a070-243c5af9bf9d) | `f149c9ae-9ebc-452f-befa-4fafedc39aad` |
| Corollary 1.3 | `CarmichaelShort.least_in_class_lichtman` | G | [c8128650](https://prove2.me/theorems/c8128650-608e-5839-8fb9-3e47b82b1dbb) | `6f7321a3-08ad-44f9-a884-5abcf0d8d4ed` |
| Corollary 1.4 | `CarmichaelShort.least_in_class_every_theta` | H | [8abdaa0c](https://prove2.me/theorems/8abdaa0c-7c6e-527b-9a89-a5003ea43edb) | `d463eea8-279f-4884-b3e5-7bde4699fc3b` |

13 private helper theorems (children created by the mission's own reductions) are listed in `manifest.json`.

Each theorem's visibility on Prove2Me at export is in `manifest.json` (`visibility_at_export`).
`tools/verify_prove2me.py` re-reads the status and visibility of every item (GET only).
