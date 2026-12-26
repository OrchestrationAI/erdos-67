# Erdős 67 · Discrepancy by dilation and entropy

[Paper and proof archive](https://doi.org/10.5281/zenodo.25645827) · [Problem statement](https://www.erdosproblems.com/67) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

For any sequence of signs and any positive threshold, some homogeneous arithmetic progression has a sum whose absolute value exceeds the threshold. This is an alternative proof of Tao’s discrepancy theorem.

## Check this repository

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof source](Proof67.lean) · [Scope and provenance](formalization.yaml)

With Git, elan and a Linux environment supporting bubblewrap, run the following commands from a fresh clone. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake comparator
```

The repository ports the published development to Lean 4.37.1. Related modules are grouped into larger source files. The deliberate `sorry` placeholders in the challenge specify the comparison targets. The solution proves those statements from the proof source. The comparison covers the sign and complex versions of the discrepancy theorem. It excludes the later spectral results.

## Published proof guide

Start with `E67.formal_signs` in `Erdos67/Discrepancy.lean`. The declaration `E67.formal_complex` treats unit complex numbers. Both statements use the interval from 1 to m as in Formal Conjectures.

## Reproduce the published proof

Download `Erdos_67_Lean_Zenodo.zip` from [Zenodo](https://zenodo.org/records/25645827) and extract it. With Git and elan installed, enter the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean Erdos67/Discrepancy.lean
```

The published sources target Lean 4.29.0 and Mathlib v4.29.0. The archive is the reference version for the paper.

## Credits

**Author and contributor** · [C. M. Hong](https://github.com/cm-hong) ([ORCID](https://orcid.org/0009-0008-3012-2822))  
**Research programme** · [OrchestrationAI.com](https://OrchestrationAI.com), Abu Dhabi, UAE  
**Research assistance** · Orchestration AI, Orly AI, Anthropic and OpenAI
