# NonlinearHodge

Lean 4 formalizations of papers on nonlinear Hodge theory. Each paper has its own Lake project and pins its Lean and Mathlib versions.

## Papers

- [Connections, metrics and Higgs fields on complex fiber bundles](ComplexFiberBundle/) by Nianzi Li and Mao Sheng ([arXiv:2602.13838](https://arxiv.org/abs/2602.13838)). The [guide to the main results](ComplexFiberBundle/README.md#main-results) links directly to the Lean declarations.
- [Nonlinear Bochner–Kodaira–Nakano identity and nonlinear Hodge correspondence for morphisms](NonlinearBKNMorphism/) by Nianzi Li and Mao Sheng ([arXiv:2607.13450](https://arxiv.org/abs/2607.13450)). The [guide to the main results](NonlinearBKNMorphism/README.md#main-results) links directly to the Lean declarations.

## Building a project

Install Git and [Elan](https://lean-lang.org/install/), then clone the repository and enter the project directory for the paper you want to build.

~~~sh
git clone https://github.com/NianziLi/NonlinearHodge.git
cd NonlinearHodge/ComplexFiberBundle
~~~

For the second paper, use `cd NonlinearHodge/NonlinearBKNMorphism` in place of the second command. From the selected project directory, run

~~~sh
lake exe cache get
lake build
~~~

Elan selects the version in `lean-toolchain`. The first build needs network access to fetch dependencies. The optional cache command downloads compiled Mathlib files to save build time. If you use VS Code, open the directory containing `lakefile.toml`.
