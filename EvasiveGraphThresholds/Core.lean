module

public import EvasiveGraphThresholds.Defs

@[expose] public section

namespace Stage3Shunt

open AanderaaKarpRosenbergConjecture
open scoped Classical

variable {n : ℕ} {I : Type} [DecidableEq I] [Fintype I]

abbrev Cell (n : ℕ) := SimpleGraph (Fin n) → Prop

def flip (i : I) (x : I → Bool) : I → Bool :=
  fun j => if j = i then !(x j) else x j

def Alt (s : Finset I) (w : (I → Bool) → ℤ) : Prop :=
  ∀ i ∈ s, ∀ x, w (flip i x) = -w x

def ReadsOne (F : (I → Bool) → SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, u ≠ v → ∃ i : I,
    ∀ x y : I → Bool, x i = y i →
      ((F x).Adj u v ↔ (F y).Adj u v)

def A (P : Cell n) (d : ℕ) (C : Cell n) : Prop :=
  ∃ (F : (Fin d → Bool) → SimpleGraph (Fin n))
    (w : (Fin d → Bool) → ℤ),
    ReadsOne F ∧ (∀ x, C (F x)) ∧ Alt Finset.univ w ∧
    (∑ x, if P (F x) then w x else 0) ≠ 0

def J (P : Cell n) (d : ℕ) (C : Cell n) : Prop :=
  ∃ Z : ℕ → Cell n → Prop, Z d C ∧
    ∀ (k : ℕ) (D : Cell n), Z (k + 1) D →
      0 < k ∧ ¬ A P (k + 1) D ∧
      (∃ G, D G ∧ P G) ∧ (∃ G, D G ∧ ¬ P G) ∧
      ∀ u v : Fin n, u ≠ v →
        ∃ E : Cell n,
          (∀ G, E G → D G) ∧
          ((∀ G, E G → G.Adj u v) ∨
           (∀ G, E G → ¬ G.Adj u v)) ∧
          (A P k E ∨ Z k E)

lemma short_sum
    (F : (I → Bool) → SimpleGraph (Fin n))
    (hr : ReadsOne F) (t : EdgeDecisionTree n) :
    ∀ (s : Finset I) (w : (I → Bool) → ℤ),
      Alt s w → t.depth < s.card →
      (∑ x, if t.eval (F x) = true then w x else 0) = 0 := by
  induction t with
  | leaf b =>
    intro s w hw hd
    have hp : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) hd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
    have hinv : Function.Involutive (flip i) := by
      intro x
      funext j
      by_cases h : j = i <;> simp [flip, h]
    let e : (I → Bool) ≃ (I → Bool) :=
      ⟨flip i, flip i, hinv, hinv⟩
    have he : (∑ x, w (flip i x)) = ∑ x, w x :=
      Equiv.sum_comp e w
    simp only [hw i hi, Finset.sum_neg_distrib] at he
    have hz : (∑ x, w x) = 0 := by omega
    cases b <;> simp [EdgeDecisionTree.eval, hz]
  | query u v huv yes no ihy ihn =>
    intro s w hw hd
    obtain ⟨i, hi⟩ := hr u v huv
    rw [EdgeDecisionTree.depth] at hd
    have hs : s.card ≤ (s.erase i).card + 1 := by
      by_cases h : i ∈ s
      · rw [Finset.card_erase_of_mem h]
        omega
      · have he : s.erase i = s := by
          ext j
          rw [Finset.mem_erase]
          exact ⟨fun hj => hj.2,
            fun hj => ⟨fun e => h (e ▸ hj), hj⟩⟩
        rw [he]
        omega
    let wy : (I → Bool) → ℤ :=
      fun x => if (F x).Adj u v then w x else 0
    let wn : (I → Bool) → ℤ :=
      fun x => if (F x).Adj u v then 0 else w x
    have hq (j : I) (hj : j ∈ s.erase i) (x : I → Bool) :
        ((F (flip j x)).Adj u v ↔ (F x).Adj u v) ∧
        w (flip j x) = -w x := by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
      refine ⟨hi (flip j x) x ?_, hw j hmem x⟩
      simp [flip, hne.symm]
    have hy : Alt (s.erase i) wy := by
      intro j hj x
      obtain ⟨ha, hb⟩ := hq j hj x
      by_cases hc : (F x).Adj u v <;> simp [wy, ha, hb, hc]
    have hn : Alt (s.erase i) wn := by
      intro j hj x
      obtain ⟨ha, hb⟩ := hq j hj x
      by_cases hc : (F x).Adj u v <;> simp [wn, ha, hb, hc]
    have hdy : yes.depth ≤ max yes.depth no.depth := le_max_left _ _
    have hdn : no.depth ≤ max yes.depth no.depth := le_max_right _ _
    have sy := ihy (s.erase i) wy hy (by omega)
    have sn := ihn (s.erase i) wn hn (by omega)
    calc
      _ = ∑ x, ((if yes.eval (F x) = true then wy x else 0) +
                 (if no.eval (F x) = true then wn x else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases h : (F x).Adj u v <;>
          simp [EdgeDecisionTree.eval, h, wy, wn]
      _ = 0 := by rw [Finset.sum_add_distrib, sy, sn, add_zero]

lemma SignedCoreExit {P C : Cell n} {d : ℕ} {t : EdgeDecisionTree n}
    (ha : A P d C)
    (ht : ∀ G, C G → (t.eval G = true ↔ P G)) :
    d ≤ t.depth := by
  obtain ⟨F, w, hr, hc, hw, hne⟩ := ha
  by_contra h
  have hd : t.depth < (Finset.univ : Finset (Fin d)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Nat.lt_of_not_ge h)
  apply hne
  refine Eq.trans ?_ (short_sum F hr t Finset.univ w hw hd)
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hp : P (F x)
  · rw [if_pos hp, if_pos ((ht (F x) (hc x)).mpr hp)]
  · have hn : ¬ t.eval (F x) = true :=
      fun he => hp ((ht (F x) (hc x)).mp he)
    rw [if_neg hp, if_neg hn]

lemma ShuntExit {P C : Cell n} {d : ℕ} {t : EdgeDecisionTree n}
    (hj : J P d C)
    (ht : ∀ G, C G → (t.eval G = true ↔ P G)) :
    d ≤ t.depth := by
  obtain ⟨Z, hZ, hstep⟩ := hj
  suffices h : ∀ (k : ℕ) (D : Cell n), A P k D ∨ Z k D →
      ∀ T : EdgeDecisionTree n,
        (∀ G, D G → (T.eval G = true ↔ P G)) → k ≤ T.depth by
    exact h d C (Or.inr hZ) t ht
  intro k
  induction k with
  | zero =>
    intro D _ T _
    exact Nat.zero_le _
  | succ k ih =>
    intro D hD T hT
    rcases hD with ha | hz
    · exact SignedCoreExit ha hT
    obtain ⟨_, _, ⟨G, hg, hpg⟩, ⟨H, hh, hph⟩, hs⟩ :=
      hstep k D hz
    cases T with
    | leaf b =>
      exfalso
      apply hph
      apply (hT H hh).mp
      simpa only [EdgeDecisionTree.eval] using (hT G hg).mpr hpg
    | query u v huv yes no =>
      obtain ⟨E, hsub, he, hE⟩ := hs u v huv
      rw [EdgeDecisionTree.depth, Nat.add_comm 1]
      apply Nat.succ_le_succ
      rcases he with hy | hn
      · refine le_trans (ih E hE yes ?_) (le_max_left _ _)
        intro X hx
        simpa only [EdgeDecisionTree.eval, if_pos (hy X hx)] using
          hT X (hsub X hx)
      · refine le_trans (ih E hE no ?_) (le_max_right _ _)
        intro X hx
        simpa only [EdgeDecisionTree.eval, if_neg (hn X hx)] using
          hT X (hsub X hx)

lemma oneCore {P C : Cell n}
    (hy : ∃ G, C G ∧ P G) (hn : ∃ G, C G ∧ ¬ P G) :
    A P 1 C := by
  obtain ⟨G, hg, hpg⟩ := hy
  obtain ⟨H, hh, hph⟩ := hn
  let F (x : Fin 1 → Bool) := if x 0 = true then G else H
  let w (x : Fin 1 → Bool) : ℤ := if x 0 = true then 1 else -1
  refine ⟨F, w, ?_, ?_, ?_, ?_⟩
  · intro u v _
    refine ⟨0, ?_⟩
    intro x y e
    simp only [F, e]
  · intro x
    dsimp only [F]
    split <;> assumption
  · intro i _ x
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases h : x 0 <;> simp [w, flip, h]
  · let y : Fin 1 → Bool := fun _ => true
    rw [Finset.sum_eq_single y]
    · simp [F, w, y, hpg]
    · intro x _ hxy
      have hx : x 0 ≠ true := by
        intro he
        apply hxy
        funext i
        rw [show i = 0 from Subsingleton.elim _ _]
        exact he
      simp only [F, if_neg hx, if_neg hph]
    · simp

lemma shunt_complete {P C : Cell n} {d : ℕ}
    (ha : ¬ A P d C)
    (hd : ∀ T : EdgeDecisionTree n,
      (∀ G, C G → (T.eval G = true ↔ P G)) → d ≤ T.depth) :
    J P d C := by
  let hard (k : ℕ) (D : Cell n) :=
    ∀ T : EdgeDecisionTree n,
      (∀ G, D G → (T.eval G = true ↔ P G)) → k ≤ T.depth
  refine ⟨fun k D => hard k D ∧ ¬ A P k D, ⟨hd, ha⟩, ?_⟩
  intro k D h
  obtain ⟨hk, hna⟩ := h
  have hy : ∃ G, D G ∧ P G := by
    by_contra he
    have hb := hk (.leaf false) (by
      intro G hG
      have hp : ¬ P G := fun hp => he ⟨G, hG, hp⟩
      simp [EdgeDecisionTree.eval, hp])
    simp [EdgeDecisionTree.depth] at hb
  have hn : ∃ G, D G ∧ ¬ P G := by
    by_contra he
    have hb := hk (.leaf true) (by
      intro G hG
      have hp : P G := by
        by_contra hp
        exact he ⟨G, hG, hp⟩
      simp [EdgeDecisionTree.eval, hp])
    simp [EdgeDecisionTree.depth] at hb
  have hp : 0 < k := by
    cases k with
    | zero => exact (hna (oneCore hy hn)).elim
    | succ k => omega
  refine ⟨hp, hna, hy, hn, ?_⟩
  intro u v huv
  let Y : Cell n := fun G => D G ∧ G.Adj u v
  let N : Cell n := fun G => D G ∧ ¬ G.Adj u v
  have hs : hard k Y ∨ hard k N := by
    by_contra he
    have h₁ : ¬ hard k Y := fun h => he (Or.inl h)
    have h₂ : ¬ hard k N := fun h => he (Or.inr h)
    unfold hard at h₁ h₂
    push_neg at h₁ h₂
    obtain ⟨ty, cy, dy⟩ := h₁
    obtain ⟨tn, cn, dn⟩ := h₂
    have hb := hk (.query u v huv ty tn) (by
      intro G hG
      by_cases hG' : G.Adj u v
      · simpa only [EdgeDecisionTree.eval, if_pos hG'] using
          cy G ⟨hG, hG'⟩
      · simpa only [EdgeDecisionTree.eval, if_neg hG'] using
          cn G ⟨hG, hG'⟩)
    rw [EdgeDecisionTree.depth] at hb
    omega
  have hc (E : Cell n) (hE : hard k E) :
      A P k E ∨ (hard k E ∧ ¬ A P k E) := by
    by_cases he : A P k E
    · exact Or.inl he
    · exact Or.inr ⟨hE, he⟩
  rcases hs with hY | hN
  · exact ⟨Y, fun _ h => h.1, Or.inl (fun _ h => h.2), hc Y hY⟩
  · exact ⟨N, fun _ h => h.1, Or.inr (fun _ h => h.2), hc N hN⟩

lemma zeroKernel_iff (P : Cell n) :
    (¬ A P (n.choose 2) (fun _ => True) →
      J P (n.choose 2) (fun _ => True)) ↔ IsEvasive P := by
  constructor
  · intro hz T hT
    have hc : ∀ G : SimpleGraph (Fin n),
        True → (T.eval G = true ↔ P G) := fun G _ => hT G
    by_cases ha : A P (n.choose 2) (fun _ => True)
    · exact SignedCoreExit ha hc
    · exact ShuntExit (hz ha) hc
  · intro he ha
    exact shunt_complete ha (fun T hT => he T (fun G => hT G trivial))

abbrev Board (n : ℕ) := Finset (Finset (Fin n))

def graphOf (b : Board n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => ({u,v} : Finset (Fin n)) ∈ b)

lemma graph_adj (b : Board n) {u v : Fin n} (huv : u ≠ v) :
    (graphOf b).Adj u v ↔ ({u,v} : Finset (Fin n)) ∈ b := by
  have hc : ({v,u} : Finset (Fin n)) = {u,v} := by
    ext i
    simp [or_comm]
  simp [graphOf, SimpleGraph.fromRel, huv, hc]

lemma split_sum {α : Type} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (z : ℤ) (f : Finset α → ℤ) :
    (∑ t ∈ (insert a s).powerset, z ^ t.card * f t) =
      (∑ t ∈ s.powerset, z ^ t.card * f t) +
      z * (∑ t ∈ s.powerset, z ^ t.card * f (insert a t)) := by
  have hn (t : Finset α) (ht : t ∈ s.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  have hs : (insert a s).powerset =
      s.powerset ∪ s.powerset.image (fun t => insert a t) := by
    ext t
    rw [Finset.mem_powerset, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro ht
      by_cases h : a ∈ t
      · right
        refine ⟨t.erase a, Finset.mem_powerset.mpr ?_, Finset.insert_erase h⟩
        intro b hb
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
        exact (Finset.mem_insert.mp (ht hmem)).resolve_left hne
      · left
        intro b hb
        exact (Finset.mem_insert.mp (ht hb)).resolve_left
          (fun e => h (e ▸ hb))
    · rintro (ht | ⟨u, hu, rfl⟩)
      · intro b hb
        exact Finset.mem_insert.mpr (Or.inr (ht hb))
      · intro b hb
        rcases Finset.mem_insert.mp hb with he | he
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_powerset.mp hu he))
  have hd : Disjoint s.powerset
      (s.powerset.image (fun t => insert a t)) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hn _ ht (Finset.mem_insert_self _ _)
  have hi : Set.InjOn (fun t : Finset α => insert a t)
      (↑s.powerset : Set (Finset α)) := by
    intro t ht u hu h
    have he := congrArg (fun q : Finset α => q.erase a) h
    change (insert a t).erase a = (insert a u).erase a at he
    simpa [hn t ht, hn u hu] using he
  rw [hs, Finset.sum_union hd, Finset.sum_image hi, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [Finset.card_insert_of_notMem (hn t ht), pow_succ]
  ring

noncomputable def W (z : ℤ) (T : EdgeDecisionTree n)
    (s b : Board n) : ℤ :=
  ∑ t ∈ s.powerset, z ^ t.card *
    (if T.eval (graphOf (b ∪ t)) = true then 1 else 0)

lemma tree_dvd (z : ℤ) (T : EdgeDecisionTree n) (s b : Board n) :
    (1 + z) ^ (s.card - T.depth) ∣ W z T s b := by
  induction T generalizing s b with
  | leaf ans =>
    have hp (r : Board n) :
        (∑ t ∈ r.powerset, z ^ t.card) = (1 + z) ^ r.card := by
      induction r using Finset.induction_on with
      | empty => simp
      | @insert a r ha ih =>
        have he := split_sum ha z (fun _ => 1)
        simp only [mul_one] at he
        rw [he, ih, Finset.card_insert_of_notMem ha, pow_succ]
        ring
    cases ans <;> simp [W, EdgeDecisionTree.eval, EdgeDecisionTree.depth, hp]
  | query u v huv yes no ihy ihn =>
    let e : Finset (Fin n) := {u,v}
    let Q := EdgeDecisionTree.query u v huv yes no
    rw [EdgeDecisionTree.depth]
    have hgo (r c : Board n) (he : e ∉ r) (hc : s.card ≤ r.card + 1) :
        (1 + z) ^ (s.card - (1 + max yes.depth no.depth)) ∣
          W z Q r c := by
      let U := if e ∈ c then yes else no
      have hu : U.depth ≤ max yes.depth no.depth := by
        by_cases h : e ∈ c
        · simpa only [U, if_pos h] using le_max_left yes.depth no.depth
        · simpa only [U, if_neg h] using le_max_right yes.depth no.depth
      have hq : W z Q r c = W z U r c := by
        unfold W
        refine Finset.sum_congr rfl ?_
        intro t ht
        have hn : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
        have hadj : (graphOf (c ∪ t)).Adj u v ↔ e ∈ c := by
          rw [graph_adj _ huv, Finset.mem_union]
          exact ⟨fun h => h.resolve_right hn, Or.inl⟩
        by_cases h : e ∈ c <;>
          simp [Q, U, EdgeDecisionTree.eval, hadj, h]
      rw [hq]
      refine dvd_trans (pow_dvd_pow (1 + z)
        (show s.card - (1 + max yes.depth no.depth) ≤
          r.card - U.depth by omega)) ?_
      by_cases h : e ∈ c
      · simpa only [U, if_pos h] using ihy r c
      · simpa only [U, if_neg h] using ihn r c
    by_cases h : e ∈ s
    · have he : e ∉ s.erase e := by simp
      have hc : s.card ≤ (s.erase e).card + 1 := by
        rw [Finset.card_erase_of_mem h]
        omega
      have hr := split_sum he z (fun t =>
        if Q.eval (graphOf (b ∪ t)) = true then (1 : ℤ) else 0)
      rw [Finset.insert_erase h] at hr
      have hcomm (t : Board n) : b ∪ insert e t = insert e b ∪ t := by
        ext j
        simp [or_assoc, or_comm, or_left_comm]
      simp only [hcomm] at hr
      change _ ∣ W z Q s b
      unfold W
      rw [hr]
      exact dvd_add (hgo _ b he hc)
        (dvd_mul_of_dvd_right (hgo _ (insert e b) he hc) z)
    · exact hgo s b h (by omega)

lemma threshold_sum {α : Type} [DecidableEq α]
    (s : Finset α) (k : ℕ) (hk : k < s.card) :
    (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card *
      (if k < t.card then 1 else 0)) ≠ 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hk)
  let r := s.erase a
  have hn : a ∉ r := by simp [r]
  have hk' : k ≤ r.card := by
    dsimp only [r]
    rw [Finset.card_erase_of_mem ha]
    omega
  let f (t : Finset α) : ℤ := if k < t.card then 1 else 0
  have hs := split_sum hn (-1) f
  rw [show insert a r = s from Finset.insert_erase ha,
    neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib] at hs
  change (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * f t) ≠ 0
  rw [hs]
  have he :
      (∑ t ∈ r.powerset,
        ((-1 : ℤ) ^ t.card * f t - (-1 : ℤ) ^ t.card * f (insert a t))) =
      ∑ t ∈ r.powerset, if t.card = k then -((-1 : ℤ) ^ k) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    have hat : a ∉ t := fun h => hn (Finset.mem_powerset.mp ht h)
    dsimp only [f]
    rw [Finset.card_insert_of_notMem hat]
    by_cases h : t.card = k
    · simp [h]
    · have hi : (k < t.card + 1) ↔ (k < t.card) := by omega
      by_cases hl : k < t.card
      · rw [if_neg h, if_pos hl, if_pos (hi.mpr hl), sub_self]
      · have hr : ¬ k < t.card + 1 := fun hp => hl (hi.mp hp)
        rw [if_neg h, if_neg hl, if_neg hr, sub_self]
  have hf : r.powerset.filter (fun t => t.card = k) = r.powersetCard k := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [he, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard]
  have hp : (0 : ℤ) < (r.card.choose k : ℤ) := by
    exact_mod_cast Nat.choose_pos hk'
  exact mul_ne_zero hp.ne' (neg_ne_zero.mpr (pow_ne_zero _ (by decide)))

noncomputable def pairCount (G : SimpleGraph (Fin n)) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∃ u v, e = {u,v} ∧ G.Adj u v)).card

lemma pairCount_graphOf (t : Board n)
    (ht : t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset) :
    pairCount (graphOf t) = t.card := by
  unfold pairCount
  apply congrArg Finset.card
  ext e
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, u, v, rfl, h⟩
    exact (graph_adj t h.ne).mp h
  · intro h
    have hm := Finset.mem_powerset.mp ht h
    refine ⟨hm, ?_⟩
    have he : e.card = 2 := (Finset.mem_powersetCard.mp hm).2
    obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp he
    refine ⟨u, v, heq, (graph_adj t huv).mpr ?_⟩
    rwa [← heq]

end Stage3Shunt

namespace AanderaaKarpRosenbergConjecture

open scoped Classical
open Stage3Shunt

/-- Every computing tree imposes an integer divisibility constraint. -/
theorem edge_profile_dvd (n : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (T : EdgeDecisionTree n) (hT : T.Computes P) (z : ℤ) :
    (1 + z) ^ (n.choose 2 - T.depth) ∣
      ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
        z ^ t.card *
          (if P (SimpleGraph.fromRel
            (fun u v => ({u,v} : Finset (Fin n)) ∈ t)) then 1 else 0) := by
  have hd := tree_dvd z T
    ((Finset.univ : Finset (Fin n)).powersetCard 2) ∅
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hd
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, Eq.trans ?_ hr⟩
  unfold W
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [Finset.empty_union]
  change z ^ t.card * (if P (graphOf t) then (1 : ℤ) else 0) = _
  by_cases hp : P (graphOf t)
  · rw [if_pos hp, if_pos ((hT _).mpr hp)]
  · have hn : ¬ T.eval (graphOf t) = true :=
      fun he => hp ((hT _).mp he)
    rw [if_neg hp, if_neg hn]

/-- A nonzero alternating edge sum forces full decision-tree depth. -/
theorem isEvasive_of_signed_sum (n : ℕ)
    (P : SimpleGraph (Fin n) → Prop)
    (hs : (∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard 2).powerset,
      (-1 : ℤ) ^ t.card *
        (if P (SimpleGraph.fromRel
          (fun u v => ({u,v} : Finset (Fin n)) ∈ t)) then 1 else 0)) ≠ 0) :
    IsEvasive P := by
  intro T hT
  by_contra h
  have hd : n.choose 2 - T.depth ≠ 0 := by omega
  have he := edge_profile_dvd n P T hT (-1)
  rw [show (1 : ℤ) + -1 = 0 by decide, zero_pow hd, zero_dvd_iff] at he
  exact hs he

/-- Every nonconstant edge-count threshold is evasive. -/
theorem edge_threshold_isEvasive (n k : ℕ) (hk : k < n.choose 2) :
    IsEvasive (fun G : SimpleGraph (Fin n) =>
      k < (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        (fun e => ∃ u v, e = {u,v} ∧ G.Adj u v)).card) := by
  change IsEvasive (fun G : SimpleGraph (Fin n) => k < pairCount G)
  apply isEvasive_of_signed_sum
  let s := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hc : k < s.card := by
    simpa only [s, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] using hk
  intro hz
  apply threshold_sum s k hc
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl ?_
  intro t ht
  have he := pairCount_graphOf t ht
  change _ = (-1 : ℤ) ^ t.card *
    (@ite ℤ (k < pairCount (graphOf t))
      (Classical.propDecidable _) 1 0)
  by_cases h : k < t.card
  · have hp : k < pairCount (graphOf t) := by rwa [he]
    rw [if_pos h, if_pos hp]
  · have hp : ¬ k < pairCount (graphOf t) := by rwa [he]
    rw [if_neg h, if_neg hp]

end AanderaaKarpRosenbergConjecture
