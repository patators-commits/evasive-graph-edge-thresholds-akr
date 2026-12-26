module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open SimpleGraph
open scoped BigOperators

namespace AanderaaKarpRosenbergConjecture

def IsGraphProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ ⦃G H : SimpleGraph (Fin n)⦄, Nonempty (G ≃g H) → (P G ↔ P H)

def IsMonotoneProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ ⦃G H : SimpleGraph (Fin n)⦄, G ≤ H → P G → P H

def IsNontrivialProperty {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  (∃ G, P G) ∧ (∃ G, ¬ P G)

inductive EdgeDecisionTree (n : ℕ) where
  | leaf (ans : Bool) : EdgeDecisionTree n
  | query (u v : Fin n) (huv : u ≠ v) (yes no : EdgeDecisionTree n) :
      EdgeDecisionTree n

noncomputable def EdgeDecisionTree.eval {n : ℕ} :
    EdgeDecisionTree n → SimpleGraph (Fin n) → Bool
  | .leaf b, _ => b
  | .query u v _ yes no, G =>
      letI := Classical.dec (G.Adj u v)
      if G.Adj u v then yes.eval G else no.eval G

def EdgeDecisionTree.depth {n : ℕ} : EdgeDecisionTree n → ℕ
  | .leaf _ => 0
  | .query _ _ _ yes no => 1 + max yes.depth no.depth

def EdgeDecisionTree.Computes {n : ℕ} (T : EdgeDecisionTree n)
    (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ G : SimpleGraph (Fin n), T.eval G = true ↔ P G

def IsEvasive {n : ℕ} (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ T : EdgeDecisionTree n, T.Computes P → n.choose 2 ≤ T.depth

end AanderaaKarpRosenbergConjecture

namespace AanderaaKarpRosenbergConjecture

open scoped Classical

theorem edge_profile_dvd (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (T : EdgeDecisionTree n) (hT : T.Computes P) (z : ℤ) :
    (1 + z) ^ (n.choose 2 - T.depth) ∣
      ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
        z ^ t.card *
          (if P (SimpleGraph.fromRel
            (fun u v => ({u,v} : Finset (Fin n)) ∈ t)) then 1 else 0) := by
  sorry

theorem isEvasive_of_signed_sum (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop)
    (hs : (∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
      (-1 : ℤ) ^ t.card *
        (if P (SimpleGraph.fromRel
          (fun u v => ({u,v} : Finset (Fin n)) ∈ t)) then 1 else 0)) ≠ 0) :
    IsEvasive P := by
  sorry

theorem edge_threshold_isEvasive (n k : ℕ) (hk : k < n.choose 2) :
    IsEvasive (fun G : SimpleGraph (Fin n) =>
      k < (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        (fun e => ∃ u v, e = {u,v} ∧ G.Adj u v)).card) := by
  sorry

end AanderaaKarpRosenbergConjecture
