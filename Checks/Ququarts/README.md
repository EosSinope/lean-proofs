# Four messages suffice for two measurements in dimension four

[Computer-assisted proof](Proof.md) · [Lean rigidity lemmas](../../Proofs/Ququarts/Rigidity.lean) · [Index](../../CONTENTS.md)

For two finite measurements in dimension four, a single four-message decoder works for all input states at the level of perfect support. This statement concerns winning with certainty. It does not reproduce the probabilities.

The proof reduces the question to configurations of two frames, rules out missing configurations with SAT, and uses exact algebra to exclude the remaining cases. The Lean library verifies the two terminal rigidity lemmas. The reduction and the enumeration also require the written argument and the Python programs.

## Replay

From this directory, with Python 3.14 on Linux, run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python audit.py
python verify.py
```

The audit checks the determinant masks and deliberately corrupts two inputs to confirm that the verifier rejects them. The verifier checks 13,504 extension records and separates 182 and 53 terminal cliques respectively. The last line should read `No surviving support. All verification checks passed.`

The default solver is Glucose. For a second implementation run `QUART_SOLVER=cadical195 python verify.py`. The two solvers share the encoding.

[Yi Yu](https://doi.org/10.5281/zenodo.25110949) obtained the same answer by a related method. See [the references](Proof.md) for attribution and limits.
