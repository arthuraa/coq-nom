# Rocq Nominal

[![CI](https://github.com/arthuraa/rocq-nom/actions/workflows/nix-github-actions.yml/badge.svg)](https://github.com/arthuraa/rocq-nom/actions/workflows/nix-github-actions.yml)

`nominal`: a theory of [nominal sets][1] with computable support, including
name restriction and [binding operators][2].

  [1]: https://link.springer.com/article/10.1007/s001650200016
  [2]: http://www.sciencedirect.com/science/article/pii/S1571066116300743

## Layout

`From nominal Require Import nominal.` imports everything below.

- `axioms.v`, `name.v`: axioms used by the library, quotients of types by
  equivalence relations defined with unique choice (`quot`, `Quot`,
  `quot_rec`; the relation's properties come from the standard
  `Equivalence` classes), and the type of names.
- `structures.v`: the hierarchy of renaming, nominal, decidable nominal and
  trivial nominal types (`supp`, `names`, ...).
- `quotient.v`: nominal quotients by equivariant equivalence relations:
  `quot R` is a nominal type when `R` has a canonical `eqvar_equiv`
  (`Canonical R_eqv := EqvarEquiv R.`), even if it lacks decidable
  equality; and the transfer of
  equality, choice and order structures to quotients by decidable relations
  (`qrepr`, `qreprK`).
- `instances/`: instances for common types, including finitely supported
  functions (`T -[fs]-> S`) and equivariant functions (`T -[eq]-> S`).
- `support/`: lemmas about supports and equivariance, and tactics that infer
  them (`solve_equivariant`, `solve_supp`, `fun[fs]`, `fun[eq]`).
  `support/fresh.v` defines freshness of a name for a value (`fresh_for`),
  which does not require `names`; lemmas about the freshness of particular
  constructions are next to them (e.g. `fresh_for_pair`, `fresh_for_bind`,
  `fresh_for_Restr`).
- `bound.v`: values with bound names (`bound l`).  `bound l` is nominal for
  any nominal `T`, and decidable and ordered when `T` is.
- `name_abs.v`: the traditional theory of name abstraction, built on
  `bound`, for any nominal `X`: abstractions (`name_abs X`, `Abs a x`), their
  equality (`Abs_eqP`) and the names fresh for them (`fresh_for_Abs`),
  concretion (`conc`), and recursion with the freshness condition for
  binders (`name_abs_rec`, `name_abs_map`).  `name_abs X` is decidable and
  ordered when `X` is.
- `restr.v`: name restriction (`restrType`, `restr T`, `elimr`, `mapr`), the
  freshness quantifier `new`, and liftings of predicates and relations to
  restricted values (`allr`, `pliftr2`).  `restr T` is nominal for any
  nominal `T`, and decidable and ordered when `T` is.
- `deriving.v`: derives nominal instances for inductive types
  (`[derive hasIndDecNominal for T]`).

## Building

Run `make` to build and `make check` to run the tests in `tests/`.  With Nix,
`nix develop` provides the dependencies and the `coq-lsp` language server, and
`nix flake check` builds and tests the library.
