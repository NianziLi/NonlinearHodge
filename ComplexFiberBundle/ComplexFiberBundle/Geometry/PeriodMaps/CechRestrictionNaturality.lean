import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Choose

/-! Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
rank-one case. In a local topological trivialization, a cover representing
a Čech class admits a finite product refinement after shrinking the base.
Closed fiber patches are retained for subsequent compactness arguments
on intersections. The compact subset may be empty. -/

open Filter Topology Set

namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w

theorem finiteProductRefinement
    {S : Type u} {C : Type v} {ι : Type w}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    (s : S) {K : Set C} (hK : IsCompact K)
    (W : ι → Set (S × C))
    (hW : ∀ y : K, ∃ i, W i ∈ 𝓝 (s, y.val)) :
    ∃ (U : Set S) (J : Finset K) (V : K → Set C) (r : K → ι),
      IsOpen U ∧ s ∈ U ∧ (∀ j, IsOpen (V j)) ∧
      K ⊆ ⋃ j ∈ J, V j ∧
      ∀ j ∈ J, U ×ˢ closure (V j) ⊆ W (r j) := by
  classical
  have hlocal : ∀ y : K, ∃ (i : ι) (A : Set S) (D : Set C),
      A ∈ 𝓝 s ∧ IsOpen D ∧ y.val ∈ D ∧ A ×ˢ closure D ⊆ W i := by
    intro y
    obtain ⟨i, hi⟩ := hW y
    rw [nhds_prod_eq] at hi
    obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp hi
    obtain ⟨d, hd, hdc, hdb⟩ := exists_mem_nhds_isClosed_subset hb
    refine ⟨i, a, interior d, ha, isOpen_interior,
      mem_interior_iff_mem_nhds.mpr hd, ?_⟩
    have hcl : closure (interior d) ⊆ d :=
      closure_minimal interior_subset hdc
    intro p hp
    exact hab ⟨hp.1, hdb (hcl hp.2)⟩
  choose r A V hA hV hy href using hlocal
  have hcover : K ⊆ ⋃ j, V j := by
    intro y h
    exact mem_iUnion.mpr ⟨⟨y, h⟩, hy ⟨y, h⟩⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover V hV hcover
  have hfinite : ∀ L : Finset K, {t : S | ∀ j ∈ L, t ∈ A j} ∈ 𝓝 s := by
    intro L
    induction L using Finset.induction_on with
    | empty => simp
    | @insert j L _ ih =>
      refine mem_of_superset (inter_mem (hA j) ih) ?_
      intro t ht k hk
      rcases Finset.mem_insert.mp hk with e | h
      · subst k
        exact ht.1
      · exact ht.2 k h
  obtain ⟨U, hU, ho, hs⟩ := mem_nhds_iff.mp (hfinite J)
  refine ⟨U, J, V, r, ho, hs, hV, hJ, ?_⟩
  intro j hj p hp
  exact href j ⟨hU hp.1 j hj, hp.2⟩

/-- Restriction to a fiber with values in germs on the base. -/
def verticalGerm {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] (s : S) (a : S × C → A) (y : C) :
    Germ (𝓝 s) A :=
  ↑(fun t : S => a (t, y))

/-- Li–Sheng, Theorem 6.32, rank-one comparison. A section locally
pulled back from the base restricts to a locally constant family of germs.
On a compact fiber patch only finitely many germs occur, and any chosen
representatives recover the section after one common shrinking of the base.
This applies in particular to the differences of local Čech lifts. -/
theorem compactSliceGerms
    {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    (s : S) {K : Set C} (hK : IsCompact K) (a : S × C → A)
    (ha : ∀ y ∈ K, ∃ b : S → A, ∀ᶠ p in 𝓝 (s, y), a p = b p.1)
    (rep : Germ (𝓝 s) A → S → A)
    (hrep : ∀ y ∈ K, (↑(rep (verticalGerm s a y)) : Germ (𝓝 s) A) =
      verticalGerm s a y) :
    (∀ y ∈ K, ∀ᶠ z in 𝓝 y, verticalGerm s a z = verticalGerm s a y) ∧
    (verticalGerm s a '' K).Finite ∧
    ∀ᶠ t in 𝓝 s, ∀ y ∈ K, a (t, y) = rep (verticalGerm s a y) t := by
  classical
  let W : K → Set (S × C) := fun j =>
    {p | verticalGerm s a p.2 = verticalGerm s a j.val ∧
      a p = rep (verticalGerm s a j.val) p.1}
  have hW : ∀ j : K, W j ∈ 𝓝 (s, j.val) := by
    intro j
    obtain ⟨b, hb⟩ := ha j.val j.property
    change {p : S × C | a p = b p.1} ∈ 𝓝 (s, j.val) at hb
    rw [nhds_prod_eq] at hb ⊢
    obtain ⟨D, hD, V, hV, hsub⟩ := mem_prod_iff.mp hb
    have hj : j.val ∈ V := mem_of_mem_nhds hV
    have he : ∀ t ∈ D, ∀ z ∈ V, a (t, z) = b t := by
      intro t ht z hz
      exact hsub (show (t, z) ∈ D ×ˢ V from ⟨ht, hz⟩)
    have hr : (fun t : S => a (t, j.val)) =ᶠ[𝓝 s]
        rep (verticalGerm s a j.val) := by
      apply Germ.coe_eq.mp
      exact (hrep j.val j.property).symm
    refine mem_prod_iff.mpr ⟨_, inter_mem hD hr, V, hV, ?_⟩
    intro p hp
    have eq : ∀ t ∈ D, a (t, p.2) = a (t, j.val) := by
      intro t ht
      exact (he t ht p.2 hp.2).trans (he t ht j.val hj).symm
    refine ⟨?_, (eq p.1 hp.1.1).trans hp.1.2⟩
    unfold verticalGerm
    apply Germ.coe_eq.mpr
    exact mem_of_superset hD eq
  obtain ⟨U, J, V, r, hU, hs, hV, hcover, href⟩ :=
    finiteProductRefinement s hK W (fun y => ⟨y, hW y⟩)
  have hpatch : ∀ y ∈ K, ∃ j ∈ J, y ∈ V j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hjJ, hmem⟩ := mem_iUnion.mp hj
    exact ⟨j, hjJ, hmem⟩
  have hval : ∀ j ∈ J, ∀ y ∈ V j,
      verticalGerm s a y = verticalGerm s a (r j).val := by
    intro j hj y hy
    have h : (s, y) ∈ W (r j) := href j hj ⟨hs, subset_closure hy⟩
    exact h.1
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj, hmem⟩ := hpatch y hy
    refine mem_of_superset ((hV j).mem_nhds hmem) ?_
    intro z hz
    exact (hval j hj z hz).trans (hval j hj y hmem).symm
  · refine (J.finite_toSet.image (fun j : K => verticalGerm s a (r j).val)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, hj, hmem⟩ := hpatch y hy
    exact ⟨j, hj, (hval j hj y hmem).symm⟩
  · refine mem_of_superset (hU.mem_nhds hs) ?_
    intro t ht y hy
    obtain ⟨j, hj, hmem⟩ := hpatch y hy
    have h : (t, y) ∈ W (r j) := href j hj ⟨ht, subset_closure hmem⟩
    rw [hval j hj y hmem]
    exact h.2

end ComplexFiberBundle.Geometry.PeriodMaps


namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w d

/-- A relation valid near every point of a compact slice holds on a
single product neighborhood of that slice. -/
theorem compactSliceUniform
    {S : Type u} {C : Type v} [TopologicalSpace S] [TopologicalSpace C]
    [RegularSpace C] (s : S) {K : Set C} (hK : IsCompact K)
    (W : Set (S × C)) (hW : ∀ y ∈ K, W ∈ 𝓝 (s, y)) :
    ∀ᶠ t in 𝓝 s, ∀ y ∈ K, (t, y) ∈ W := by
  obtain ⟨U, J, V, r, hU, hs, _, hcover, href⟩ :=
    finiteProductRefinement s hK (fun _ : Unit => W)
      (fun y => ⟨(), hW y.val y.property⟩)
  refine mem_of_superset (hU.mem_nhds hs) ?_
  intro t ht y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hy)
  obtain ⟨hjJ, hmem⟩ := mem_iUnion.mp hj
  exact href j hjJ ⟨ht, subset_closure hmem⟩

/-- A locally pulled-back function whose vertical germ agrees with a
locally constant choice of representatives agrees with those
representatives uniformly after shrinking the base. -/
theorem compactSliceEquation
    {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    (s : S) {K : Set C} (hK : IsCompact K)
    (a : S × C → A) (b : C → S → A)
    (ha : ∀ y ∈ K, ∃ f : S → A, ∀ᶠ p in 𝓝 (s, y), a p = f p.1)
    (hb : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, b z = b y)
    (he : ∀ y ∈ K, verticalGerm s a y = (↑(b y) : Germ (𝓝 s) A)) :
    ∀ᶠ t in 𝓝 s, ∀ y ∈ K, a (t, y) = b y t := by
  apply compactSliceUniform s hK {p : S × C | a p = b p.2 p.1}
  intro y hy
  obtain ⟨f, hf⟩ := ha y hy
  change {p : S × C | a p = f p.1} ∈ 𝓝 (s, y) at hf
  rw [nhds_prod_eq] at hf ⊢
  obtain ⟨D, hD, V, hV, hsub⟩ := mem_prod_iff.mp hf
  have hyV : y ∈ V := mem_of_mem_nhds hV
  have heq : (fun t : S => a (t, y)) =ᶠ[𝓝 s] b y :=
    Germ.coe_eq.mp (he y hy)
  refine mem_prod_iff.mpr ⟨_, inter_mem hD heq, _, inter_mem hV (hb y hy), ?_⟩
  intro p hp
  have h₁ : a p = f p.1 := hsub ⟨hp.1.1, hp.2.1⟩
  have h₂ : a (p.1, y) = f p.1 :=
    hsub (show (p.1, y) ∈ D ×ˢ V from ⟨hp.1.1, hyV⟩)
  change a p = b p.2 p.1
  rw [show b p.2 = b y from hp.2.2]
  exact h₁.trans (h₂.symm.trans hp.1.2)

/-- Li–Sheng, Theorem 6.32, rank-one comparison. On a finite family
of compact closed fiber patches, a pulled-back Čech cochain becomes a
coboundary after shrinking precisely when its restriction to coefficient
germs is a coboundary. The predicate P specifies the allowed base germs.
The last equation is written for arbitrary representatives of the two
germs, with the Čech sign convention b_j - b_i. No connectedness of the
overlaps or nonemptiness of the patches is required. -/
theorem compactCechCoboundary_iff
    {S : Type u} {C : Type v} {A : Type w} {ι : Type d}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    [Sub A] [Finite ι]
    (s : S) (K : ι → Set C) (hK : ∀ i, IsCompact (K i))
    (hclosed : ∀ i, IsClosed (K i))
    (P : Germ (𝓝 s) A → Prop) (a : ι → ι → S × C → A)
    (ha : ∀ i j, ∀ y ∈ K i ∩ K j,
      ∃ f : S → A, ∀ᶠ p in 𝓝 (s, y), a i j p = f p.1) :
    (∃ c : ι → S × C → A,
      (∀ i, ∀ y ∈ K i, P (verticalGerm s (c i) y) ∧
        ∃ f : S → A, ∀ᶠ p in 𝓝 (s, y), c i p = f p.1) ∧
      ∀ᶠ t in 𝓝 s, ∀ i j, ∀ y ∈ K i ∩ K j,
        a i j (t, y) = c j (t, y) - c i (t, y)) ↔
    (∃ b : ι → C → Germ (𝓝 s) A,
      (∀ i, ∀ y ∈ K i, P (b i y) ∧ ∀ᶠ z in 𝓝 y, b i z = b i y) ∧
      ∀ i j, ∀ y ∈ K i ∩ K j, ∀ f g : S → A,
        (↑f : Germ (𝓝 s) A) = b i y → (↑g : Germ (𝓝 s) A) = b j y →
        verticalGerm s (a i j) y =
          (↑(fun t => g t - f t) : Germ (𝓝 s) A)) := by
  classical
  have hsur : ∀ q : Germ (𝓝 s) A, ∃ f : S → A,
      (↑f : Germ (𝓝 s) A) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose rep hrep using hsur
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨fun i => verticalGerm s (c i), ?_, ?_⟩
    · intro i y hy
      have hloc := compactSliceGerms s (hK i) (c i)
        (fun z hz => (hc i z hz).2) rep (fun z _ => hrep _)
      exact ⟨(hc i y hy).1, hloc.1 y hy⟩
    · intro i j y hy f g hf hg
      have hi : f =ᶠ[𝓝 s] (fun t => c i (t, y)) := Germ.coe_eq.mp hf
      have hj : g =ᶠ[𝓝 s] (fun t => c j (t, y)) := Germ.coe_eq.mp hg
      unfold verticalGerm
      apply Germ.coe_eq.mpr
      refine mem_of_superset (inter_mem he (inter_mem hi hj)) ?_
      intro t ht
      change a i j (t, y) = g t - f t
      rw [show g t = c j (t, y) from ht.2.2,
        show f t = c i (t, y) from ht.2.1]
      exact ht.1 i j y hy
  · rintro ⟨b, hb, he⟩
    let c : ι → S × C → A := fun i p => rep (b i p.2) p.1
    refine ⟨c, ?_, ?_⟩
    · intro i y hy
      have hcy : verticalGerm s (c i) y = b i y := hrep (b i y)
      refine ⟨hcy.symm ▸ (hb i y hy).1, rep (b i y), ?_⟩
      change {p : S × C | c i p = rep (b i y) p.1} ∈ 𝓝 (s, y)
      rw [nhds_prod_eq]
      refine mem_prod_iff.mpr ⟨Set.univ, univ_mem, _, (hb i y hy).2, ?_⟩
      intro p hp
      change rep (b i p.2) p.1 = rep (b i y) p.1
      rw [show b i p.2 = b i y from hp.2]
    · apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      let d : C → S → A := fun y t => rep (b j y) t - rep (b i y) t
      have hd : ∀ y ∈ K i ∩ K j, ∀ᶠ z in 𝓝 y, d z = d y := by
        intro y hy
        refine mem_of_superset
          (inter_mem (hb i y hy.1).2 (hb j y hy.2).2) ?_
        intro z hz
        funext t
        change rep (b j z) t - rep (b i z) t =
          rep (b j y) t - rep (b i y) t
        rw [show b i z = b i y from hz.1, show b j z = b j y from hz.2]
      exact compactSliceEquation s ((hK i).inter_right (hclosed j))
        (a i j) d (ha i j) hd
        (fun y hy => he i j y hy (rep (b i y)) (rep (b j y))
          (hrep _) (hrep _))

end ComplexFiberBundle.Geometry.PeriodMaps


namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w d

/-- At a point of a product chart, a section of the inverse image
is locally represented by a base function with an allowed germ. -/
def PulledAt {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] [TopologicalSpace C]
    (P : ∀ t : S, Germ (𝓝 t) A → Prop) (a : S × C → A)
    (p : S × C) : Prop :=
  P p.1 (verticalGerm p.1 a p.2) ∧
    ∃ f : S → A, ∀ᶠ q in 𝓝 p, a q = f q.1

/-- A locally constant family of allowed germs on a compact patch
lifts to a section over a common base neighborhood. The locality condition
on P applies to both locally constant and holomorphic base functions. -/
theorem compactSliceLift
    {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    (s : S) {K : Set C} (hK : IsCompact K)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (hP : ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
      ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A))
    (rep : Germ (𝓝 s) A → S → A)
    (hrep : ∀ q, (↑(rep q) : Germ (𝓝 s) A) = q)
    (b : C → Germ (𝓝 s) A)
    (hb : ∀ y ∈ K, P s (b y) ∧ ∀ᶠ z in 𝓝 y, b z = b y) :
    ∀ᶠ t in 𝓝 s, ∀ y ∈ K,
      PulledAt P (fun p : S × C => rep (b p.2) p.1) (t, y) := by
  apply compactSliceUniform s hK
    {p : S × C | PulledAt P (fun q : S × C => rep (b q.2) q.1) p}
  intro y hy
  have hbase := hP (rep (b y)) (by
    rw [hrep]
    exact (hb y hy).1)
  obtain ⟨V, hV, ho, hyV⟩ := mem_nhds_iff.mp (hb y hy).2
  rw [nhds_prod_eq]
  refine mem_prod_iff.mpr ⟨_, hbase, V, ho.mem_nhds hyV, ?_⟩
  rintro ⟨t, z⟩ hp
  have hz : b z = b y := hV hp.2
  refine ⟨?_, rep (b y), ?_⟩
  · change P t (↑(rep (b z)) : Germ (𝓝 t) A)
    rw [hz]
    exact hp.1
  · change {q : S × C | rep (b q.2) q.1 = rep (b y) q.1} ∈ 𝓝 (t, z)
    rw [nhds_prod_eq]
    refine mem_prod_iff.mpr ⟨Set.univ, univ_mem, V, ho.mem_nhds hp.2, ?_⟩
    intro q hq
    change rep (b q.2) q.1 = rep (b y) q.1
    rw [show b q.2 = b y from hV hq.2]

/-- Li–Sheng, Nonlinear harmonic bundles, Theorem 6.32, rank-one case.
On finitely many compact closed fiber patches, a germ-valued Čech
one-cocycle lifts after shrinking the base. Conversely, restriction of
a product cocycle gives exactly the germ cocycle relation. The equation
in germs is expressed using representatives, with a_ik = a_ij + a_jk.
The functions are extended arbitrarily off their overlaps, where no
section or cocycle condition is imposed. -/
theorem compactCechCocycle_iff
    {S : Type u} {C : Type v} {A : Type w} {ι : Type d}
    [TopologicalSpace S] [TopologicalSpace C] [RegularSpace C]
    [Add A] [Finite ι]
    (s : S) (K : ι → Set C) (hK : ∀ i, IsCompact (K i))
    (hclosed : ∀ i, IsClosed (K i))
    (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (hP : ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
      ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A))
    (b : ι → ι → C → Germ (𝓝 s) A) :
    (∃ a : ι → ι → S × C → A,
      (∀ i j y, verticalGerm s (a i j) y = b i j y) ∧
      (∀ᶠ t in 𝓝 s, ∀ i j, ∀ y ∈ K i ∩ K j,
        PulledAt P (a i j) (t, y)) ∧
      ∀ᶠ t in 𝓝 s, ∀ i j k, ∀ y ∈ (K i ∩ K j) ∩ K k,
        a i k (t, y) = a i j (t, y) + a j k (t, y)) ↔
    (∀ i j, ∀ y ∈ K i ∩ K j,
      P s (b i j y) ∧ ∀ᶠ z in 𝓝 y, b i j z = b i j y) ∧
    (∀ i j k, ∀ y ∈ (K i ∩ K j) ∩ K k,
      ∃ f g : S → A, (↑f : Germ (𝓝 s) A) = b i j y ∧
        (↑g : Germ (𝓝 s) A) = b j k y ∧
        (↑(fun t => f t + g t) : Germ (𝓝 s) A) = b i k y) := by
  classical
  have hsur : ∀ q : Germ (𝓝 s) A, ∃ f : S → A,
      (↑f : Germ (𝓝 s) A) = q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  choose rep hrep using hsur
  constructor
  · rintro ⟨a, he, hsec, hrel⟩
    have hs : ∀ i j, ∀ y ∈ K i ∩ K j,
        PulledAt P (a i j) (s, y) := mem_of_mem_nhds hsec
    constructor
    · intro i j y hy
      have hloc := compactSliceGerms s ((hK i).inter_right (hclosed j))
        (a i j) (fun z hz => (hs i j z hz).2) rep (fun _ _ => hrep _)
      constructor
      · rw [← he i j y]
        exact (hs i j y hy).1
      · refine mem_of_superset (hloc.1 y hy) ?_
        intro z hz
        change b i j z = b i j y
        rw [← he i j z, ← he i j y]
        exact hz
    · intro i j k y hy
      refine ⟨fun t => a i j (t, y), fun t => a j k (t, y),
        he i j y, he j k y, ?_⟩
      rw [← he i k y]
      unfold verticalGerm
      apply Germ.coe_eq.mpr
      refine mem_of_superset hrel ?_
      intro t ht
      exact (ht i j k y hy).symm
  · rintro ⟨hb, hc⟩
    let a : ι → ι → S × C → A := fun i j p => rep (b i j p.2) p.1
    have he : ∀ i j y, verticalGerm s (a i j) y = b i j y :=
      fun i j y => hrep (b i j y)
    have hsec : ∀ i j, ∀ᶠ t in 𝓝 s, ∀ y ∈ K i ∩ K j,
        PulledAt P (a i j) (t, y) := by
      intro i j
      exact compactSliceLift s ((hK i).inter_right (hclosed j))
        P hP rep hrep (b i j) (hb i j)
    refine ⟨a, he, ?_, ?_⟩
    · apply Filter.eventually_all.mpr
      intro i
      exact Filter.eventually_all.mpr (hsec i)
    · apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      apply Filter.eventually_all.mpr
      intro k
      have htr : IsCompact ((K i ∩ K j) ∩ K k) :=
        ((hK i).inter_right (hclosed j)).inter_right (hclosed k)
      have hs : ∀ y ∈ K i ∩ K k, PulledAt P (a i k) (s, y) :=
        mem_of_mem_nhds (hsec i k)
      let d : C → S → A := fun y t => rep (b i j y) t + rep (b j k y) t
      have hd : ∀ y ∈ (K i ∩ K j) ∩ K k, ∀ᶠ z in 𝓝 y, d z = d y := by
        intro y hy
        refine mem_of_superset (inter_mem (hb i j y hy.1).2
          (hb j k y ⟨hy.1.2, hy.2⟩).2) ?_
        intro z hz
        funext t
        change rep (b i j z) t + rep (b j k z) t =
          rep (b i j y) t + rep (b j k y) t
        rw [show b i j z = b i j y from hz.1,
          show b j k z = b j k y from hz.2]
      refine compactSliceEquation s htr (a i k) d
        (fun y hy => (hs y ⟨hy.1.1, hy.2⟩).2) hd ?_
      intro y hy
      obtain ⟨f, g, hf, hg, hfg⟩ := hc i j k y hy
      have hi : f =ᶠ[𝓝 s] rep (b i j y) :=
        Germ.coe_eq.mp (hf.trans (hrep _).symm)
      have hj : g =ᶠ[𝓝 s] rep (b j k y) :=
        Germ.coe_eq.mp (hg.trans (hrep _).symm)
      rw [he i k y, ← hfg]
      apply Germ.coe_eq.mpr
      refine mem_of_superset (inter_mem hi hj) ?_
      intro t ht
      change f t + g t = rep (b i j y) t + rep (b j k y) t
      rw [show f t = rep (b i j y) t from ht.1,
        show g t = rep (b j k y) t from ht.2]

end ComplexFiberBundle.Geometry.PeriodMaps


namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w d

/-- A finite refinement by closed patches whose interiors still cover
C. Compactness of the patches permits simultaneous shrinking on all
Čech overlaps, including disconnected overlaps. -/
structure ClosedCechRefinement {C : Type v} [TopologicalSpace C]
    {ι : Type d} (V : ι → Set C) where
  J : Type v
  finiteIndex : Finite J
  index : J → ι
  patch : J → Set C
  closed : ∀ j, IsClosed (patch j)
  cover : ∀ y : C, ∃ j, y ∈ interior (patch j)
  sub : ∀ j, patch j ⊆ V (index j)

theorem existsClosedCechRefinement
    {C : Type v} {ι : Type d} [TopologicalSpace C]
    [CompactSpace C] [RegularSpace C]
    (V : ι → Set C) (hV : ∀ y : C, ∃ i, V i ∈ 𝓝 y) :
    Nonempty (ClosedCechRefinement V) := by
  classical
  have hlocal : ∀ y : C, ∃ (i : ι) (D : Set C),
      D ∈ 𝓝 y ∧ IsClosed D ∧ D ⊆ V i := by
    intro y
    obtain ⟨i, hi⟩ := hV y
    obtain ⟨D, hD, hc, hs⟩ := exists_mem_nhds_isClosed_subset hi
    exact ⟨i, D, hD, hc, hs⟩
  choose r K hn hc hs using hlocal
  have hcover : (Set.univ : Set C) ⊆ ⋃ y, interior (K y) := by
    intro y _
    exact mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hn y)⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun y => interior (K y)) (fun _ => isOpen_interior) hcover
  refine ⟨⟨↥J, inferInstance, fun j => r j.val, fun j => K j.val,
    fun j => hc j.val, ?_, fun j => hs j.val⟩⟩
  intro y
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (Set.mem_univ y))
  obtain ⟨hjJ, hy⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hjJ⟩, hy⟩

/-- The local inverse-image condition persists on a neighborhood
when membership in the base sheaf is local on representatives. -/
theorem pulledAt_eventually
    {S : Type u} {C : Type v} {A : Type w}
    [TopologicalSpace S] [TopologicalSpace C]
    (s : S) (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (hP : ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
      ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A))
    (a : S × C → A) (y : C) (ha : PulledAt P a (s, y)) :
    ∀ᶠ p in 𝓝 (s, y), PulledAt P a p := by
  obtain ⟨hallowed, b, hb⟩ := ha
  change {q : S × C | a q = b q.1} ∈ 𝓝 (s, y) at hb
  obtain ⟨W, hW, ho, hy⟩ := mem_nhds_iff.mp hb
  have he : ∀ t z, (t, z) ∈ W →
      verticalGerm t a z = (↑b : Germ (𝓝 t) A) := by
    intro t z hz
    have hn := ho.mem_nhds hz
    rw [nhds_prod_eq] at hn
    obtain ⟨D, hD, E, hE, hDE⟩ := mem_prod_iff.mp hn
    unfold verticalGerm
    apply Germ.coe_eq.mpr
    refine mem_of_superset hD ?_
    intro t' ht'
    exact hW (hDE (show (t', z) ∈ D ×ˢ E from
      ⟨ht', mem_of_mem_nhds hE⟩))
  have hp : P s (↑b : Germ (𝓝 s) A) := by
    rw [← he s y hy]
    exact hallowed
  have hbase := hP b hp
  have hn : {p : S × C | P p.1 (↑b : Germ (𝓝 p.1) A)} ∈
      𝓝 (s, y) := by
    rw [nhds_prod_eq]
    refine mem_prod_iff.mpr ⟨_, hbase, Set.univ, univ_mem, ?_⟩
    intro p h
    exact h.1
  refine mem_of_superset (inter_mem (ho.mem_nhds hy) hn) ?_
  rintro ⟨t, z⟩ h
  refine ⟨?_, b, ?_⟩
  · change P t (verticalGerm t a z)
    rw [he t z h.1]
    exact h.2
  · exact mem_of_superset (ho.mem_nhds h.1) hW

/-- Li–Sheng, Nonlinear harmonic bundles, Theorem 6.32, rank-one
case. A germ-valued cocycle on any fiber cover lifts on the open
interiors of a finite closed refinement, over one open base neighborhood.
Its restriction is the ordinary reindexing of the original cocycle. -/
theorem liftCechCocycleOnRefinement
    {S : Type u} {C : Type v} {A : Type w} {ι : Type d}
    [TopologicalSpace S] [TopologicalSpace C]
    [CompactSpace C] [RegularSpace C] [Add A]
    (s : S) {V : ι → Set C} (R : ClosedCechRefinement V)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (hP : ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
      ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A))
    (b : ι → ι → C → Germ (𝓝 s) A)
    (hb : ∀ i j, ∀ y ∈ V i ∩ V j,
      P s (b i j y) ∧ ∀ᶠ z in 𝓝 y, b i j z = b i j y)
    (hc : ∀ i j k, ∀ y ∈ (V i ∩ V j) ∩ V k,
      ∃ f g : S → A, (↑f : Germ (𝓝 s) A) = b i j y ∧
        (↑g : Germ (𝓝 s) A) = b j k y ∧
        (↑(fun t => f t + g t) : Germ (𝓝 s) A) = b i k y) :
    ∃ (U : Set S) (a : R.J → R.J → S × C → A),
      IsOpen U ∧ s ∈ U ∧
      (∀ i j y, verticalGerm s (a i j) y = b (R.index i) (R.index j) y) ∧
      (∀ t ∈ U, ∀ i j, ∀ y ∈ interior (R.patch i) ∩ interior (R.patch j),
        PulledAt P (a i j) (t, y)) ∧
      (∀ t ∈ U, ∀ i j k, ∀ y ∈
        (interior (R.patch i) ∩ interior (R.patch j)) ∩ interior (R.patch k),
        a i k (t, y) = a i j (t, y) + a j k (t, y)) := by
  letI : Finite R.J := R.finiteIndex
  have hK : ∀ i, IsCompact (R.patch i) :=
    fun i => (R.closed i).isCompact
  have h := (compactCechCocycle_iff s R.patch hK R.closed P hP
    (fun i j => b (R.index i) (R.index j))).mpr
  have hres :
      (∀ i j, ∀ y ∈ R.patch i ∩ R.patch j,
        P s (b (R.index i) (R.index j) y) ∧
        ∀ᶠ z in 𝓝 y, b (R.index i) (R.index j) z =
          b (R.index i) (R.index j) y) ∧
      (∀ i j k, ∀ y ∈ (R.patch i ∩ R.patch j) ∩ R.patch k,
        ∃ f g : S → A,
          (↑f : Germ (𝓝 s) A) = b (R.index i) (R.index j) y ∧
          (↑g : Germ (𝓝 s) A) = b (R.index j) (R.index k) y ∧
          (↑(fun t => f t + g t) : Germ (𝓝 s) A) =
            b (R.index i) (R.index k) y) := by
    constructor
    · intro i j y hy
      exact hb _ _ y ⟨R.sub i hy.1, R.sub j hy.2⟩
    · intro i j k y hy
      exact hc _ _ _ y ⟨⟨R.sub i hy.1.1, R.sub j hy.1.2⟩, R.sub k hy.2⟩
  obtain ⟨a, he, hsec, hrel⟩ := h hres
  obtain ⟨U, hU, ho, hs⟩ := mem_nhds_iff.mp (inter_mem hsec hrel)
  refine ⟨U, a, ho, hs, he, ?_, ?_⟩
  · intro t ht i j y hy
    exact (hU ht).1 i j y ⟨interior_subset hy.1, interior_subset hy.2⟩
  · intro t ht i j k y hy
    exact (hU ht).2 i j k y
      ⟨⟨interior_subset hy.1.1, interior_subset hy.1.2⟩, interior_subset hy.2⟩

/-- The injectivity calculation for the neighborhood colimit. A
coboundary witness for the germ restriction of a product cochain lifts
to actual inverse-image sections on the refined open cover. Both the
section condition and the coboundary equation hold over the same open
neighborhood of s. -/
theorem liftCechCoboundaryOnRefinement
    {S : Type u} {C : Type v} {A : Type w} {ι : Type d}
    [TopologicalSpace S] [TopologicalSpace C]
    [CompactSpace C] [RegularSpace C] [Sub A]
    (s : S) {V : ι → Set C} (R : ClosedCechRefinement V)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (hP : ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
      ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A))
    (a : ι → ι → S × C → A)
    (ha : ∀ i j, ∀ y ∈ V i ∩ V j, PulledAt P (a i j) (s, y))
    (b : ι → C → Germ (𝓝 s) A)
    (hb : ∀ i, ∀ y ∈ V i,
      P s (b i y) ∧ ∀ᶠ z in 𝓝 y, b i z = b i y)
    (he : ∀ i j, ∀ y ∈ V i ∩ V j, ∀ f g : S → A,
      (↑f : Germ (𝓝 s) A) = b i y → (↑g : Germ (𝓝 s) A) = b j y →
      verticalGerm s (a i j) y =
        (↑(fun t => g t - f t) : Germ (𝓝 s) A)) :
    ∃ (U : Set S) (c : R.J → S × C → A),
      IsOpen U ∧ s ∈ U ∧
      (∀ t ∈ U, ∀ i, ∀ y ∈ interior (R.patch i),
        PulledAt P (c i) (t, y)) ∧
      (∀ t ∈ U, ∀ i j, ∀ y ∈ interior (R.patch i) ∩ interior (R.patch j),
        a (R.index i) (R.index j) (t, y) = c j (t, y) - c i (t, y)) := by
  letI : Finite R.J := R.finiteIndex
  have hK : ∀ i, IsCompact (R.patch i) :=
    fun i => (R.closed i).isCompact
  have hloc : ∀ i j, ∀ y ∈ R.patch i ∩ R.patch j,
      ∃ f : S → A, ∀ᶠ p in 𝓝 (s, y),
        a (R.index i) (R.index j) p = f p.1 := by
    intro i j y hy
    exact (ha _ _ y ⟨R.sub i hy.1, R.sub j hy.2⟩).2
  have h := (compactCechCoboundary_iff s R.patch hK R.closed (P s)
    (fun i j => a (R.index i) (R.index j)) hloc).mpr
  obtain ⟨c, hc, hrel⟩ := h ⟨fun i => b (R.index i),
    fun i y hy => hb _ y (R.sub i hy),
    fun i j y hy => he _ _ y ⟨R.sub i hy.1, R.sub j hy.2⟩⟩
  have hsec : ∀ᶠ t in 𝓝 s, ∀ i, ∀ y ∈ R.patch i,
      PulledAt P (c i) (t, y) := by
    apply Filter.eventually_all.mpr
    intro i
    apply compactSliceUniform s (hK i) {p : S × C | PulledAt P (c i) p}
    intro y hy
    exact pulledAt_eventually s P hP (c i) y (hc i y hy)
  obtain ⟨U, hU, ho, hs⟩ := mem_nhds_iff.mp (inter_mem hsec hrel)
  refine ⟨U, c, ho, hs, ?_, ?_⟩
  · intro t ht i y hy
    exact (hU ht).1 i y (interior_subset hy)
  · intro t ht i j y hy
    exact (hU ht).2 i j y ⟨interior_subset hy.1, interior_subset hy.2⟩

end ComplexFiberBundle.Geometry.PeriodMaps

namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w d

/-- Closed patches with covering interiors, used to compute the
neighborhood colimit in the rank-one case of Li–Sheng, Theorem 6.32.
There is no connectedness condition on intersections. -/
structure CompactCechCover (C : Type v) [TopologicalSpace C] where
  J : Type v
  finiteIndex : Finite J
  patch : J → Set C
  closed : ∀ i, IsClosed (patch i)
  cover : ∀ y : C, ∃ i, y ∈ interior (patch i)

def ClosedCechRefinement.toCover
    {C : Type v} [TopologicalSpace C] {ι : Type d} {V : ι → Set C}
    (R : ClosedCechRefinement V) : CompactCechCover C :=
  ⟨R.J, R.finiteIndex, R.patch, R.closed, R.cover⟩

variable {S : Type u} {A : Type w} [TopologicalSpace S] [AddCommGroup A]

/-- Product cocycles defined over some neighborhood of the base point.
The two eventual conditions can be imposed on a single open neighborhood
by intersecting them and taking the interior. -/
structure ProductOne (C : Type v) [TopologicalSpace C] (s : S)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop) where
  D : CompactCechCover C
  val : D.J → D.J → S × C → A
  sections : ∀ᶠ t in 𝓝 s, ∀ i j, ∀ y ∈ D.patch i ∩ D.patch j,
    PulledAt P (val i j) (t, y)
  cocycle : ∀ᶠ t in 𝓝 s, ∀ i j k, ∀ y ∈ (D.patch i ∩ D.patch j) ∩ D.patch k,
    val i k (t, y) = val i j (t, y) + val j k (t, y)

/-- A fiber cocycle with locally constant values in the permitted
base germs. Addition is expressed on representatives. -/
structure FiberOne (C : Type v) [TopologicalSpace C] (s : S)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop) where
  D : CompactCechCover C
  val : D.J → D.J → C → Germ (𝓝 s) A
  sections : ∀ i j, ∀ y ∈ D.patch i ∩ D.patch j,
    P s (val i j y) ∧ ∀ᶠ z in 𝓝 y, val i j z = val i j y
  cocycle : ∀ i j k, ∀ y ∈ (D.patch i ∩ D.patch j) ∩ D.patch k,
    ∃ f g : S → A, (↑f : Germ (𝓝 s) A) = val i j y ∧
      (↑g : Germ (𝓝 s) A) = val j k y ∧
      (↑(fun t => f t + g t) : Germ (𝓝 s) A) = val i k y

variable {C : Type v} [TopologicalSpace C] {s : S}
  {P : ∀ t : S, Germ (𝓝 t) A → Prop}

/-- An elementary change of representative consists of a refinement,
a shrinking of the base neighborhood, and a Čech coboundary. -/
def ProductOne.refines (p q : ProductOne C s P) : Prop :=
  ∃ r : q.D.J → p.D.J, (∀ i, q.D.patch i ⊆ p.D.patch (r i)) ∧
    ∃ c : q.D.J → S × C → A,
      (∀ᶠ t in 𝓝 s, ∀ i, ∀ y ∈ q.D.patch i, PulledAt P (c i) (t, y)) ∧
      ∀ᶠ t in 𝓝 s, ∀ i j, ∀ y ∈ q.D.patch i ∩ q.D.patch j,
        q.val i j (t, y) - p.val (r i) (r j) (t, y) = c j (t, y) - c i (t, y)

/-- The analogous change on the fiber. The last equation is independent
of all four choices of representatives of coefficient germs. -/
def FiberOne.refines (p q : FiberOne C s P) : Prop :=
  ∃ r : q.D.J → p.D.J, (∀ i, q.D.patch i ⊆ p.D.patch (r i)) ∧
    ∃ b : q.D.J → C → Germ (𝓝 s) A,
      (∀ i, ∀ y ∈ q.D.patch i,
        P s (b i y) ∧ ∀ᶠ z in 𝓝 y, b i z = b i y) ∧
      ∀ i j, ∀ y ∈ q.D.patch i ∩ q.D.patch j, ∀ f g u v : S → A,
        (↑f : Germ (𝓝 s) A) = b i y → (↑g : Germ (𝓝 s) A) = b j y →
        (↑u : Germ (𝓝 s) A) = q.val i j y →
        (↑v : Germ (𝓝 s) A) = p.val (r i) (r j) y →
        (↑(fun t => u t - v t) : Germ (𝓝 s) A) =
          (↑(fun t => g t - f t) : Germ (𝓝 s) A)

abbrev ProductCechHOne (C : Type v) [TopologicalSpace C] (s : S)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop) :=
  Quot (ProductOne.refines (C := C) (s := s) (P := P))

abbrev FiberCechHOne (C : Type v) [TopologicalSpace C] (s : S)
    (P : ∀ t : S, Germ (𝓝 t) A → Prop) :=
  Quot (FiberOne.refines (C := C) (s := s) (P := P))

theorem FiberOne.refines_refl
    (hzero : P s (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A))
    (p : FiberOne C s P) : p.refines p := by
  refine ⟨id, fun _ => Set.Subset.rfl,
    fun _ _ => (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A), ?_, ?_⟩
  · intro i y hy
    exact ⟨hzero, Eventually.of_forall (fun _ => rfl)⟩
  · intro i j y hy f g u v hf hg hu hv
    have huv : u =ᶠ[𝓝 s] v := Germ.coe_eq.mp (hu.trans hv.symm)
    have hgf : g =ᶠ[𝓝 s] f := Germ.coe_eq.mp (hg.trans hf.symm)
    apply Germ.coe_eq.mpr
    refine mem_of_superset (inter_mem huv hgf) ?_
    intro t ht
    change u t - v t = g t - f t
    rw [show u t = v t from ht.1, show g t = f t from ht.2,
      sub_self, sub_self]

variable [CompactSpace C] [RegularSpace C]

/-- The locality condition is needed for lifting germs. -/
def BaseGermsLocal (s : S) (P : ∀ t : S, Germ (𝓝 t) A → Prop) : Prop :=
  ∀ f : S → A, P s (↑f : Germ (𝓝 s) A) →
    ∀ᶠ t in 𝓝 s, P t (↑f : Germ (𝓝 t) A)

/-- Restriction preserves the index set and takes the vertical germ
of every entry of the cocycle. -/
def ProductOne.toFiber (hP : BaseGermsLocal s P) (p : ProductOne C s P) :
    FiberOne C s P := by
  letI : Finite p.D.J := p.D.finiteIndex
  have h := (compactCechCocycle_iff s p.D.patch
    (fun i => (p.D.closed i).isCompact) p.D.closed P hP
    (fun i j => verticalGerm s (p.val i j))).mp
    ⟨p.val, fun _ _ _ => rfl, p.sections, p.cocycle⟩
  exact ⟨p.D, fun i j => verticalGerm s (p.val i j), h.1, h.2⟩

theorem ProductOne.toFiber_surjective (hP : BaseGermsLocal s P) :
    Function.Surjective (ProductOne.toFiber (C := C) hP) := by
  rintro ⟨D, b, hb, hc⟩
  letI : Finite D.J := D.finiteIndex
  obtain ⟨a, he, hsec, hrel⟩ := (compactCechCocycle_iff s D.patch
    (fun i => (D.closed i).isCompact) D.closed P hP b).mpr ⟨hb, hc⟩
  have eq : (fun i j => verticalGerm s (a i j)) = b := by
    funext i j y
    exact he i j y
  subst b
  exact ⟨⟨D, a, hsec, hrel⟩, rfl⟩

/-- Reflection of an elementary change of representative is the
injectivity calculation. Compactness permits the lifted zero-cochain
to be a genuine section on every patch over the same neighborhood. -/
theorem ProductOne.refines_iff_toFiber (hP : BaseGermsLocal s P)
    (p q : ProductOne C s P) :
    p.refines q ↔ (p.toFiber hP).refines (q.toFiber hP) := by
  letI : Finite q.D.J := q.D.finiteIndex
  have hK : ∀ i, IsCompact (q.D.patch i) :=
    fun i => (q.D.closed i).isCompact
  have hp : ∀ i j, ∀ y ∈ p.D.patch i ∩ p.D.patch j,
      PulledAt P (p.val i j) (s, y) := mem_of_mem_nhds p.sections
  have hq : ∀ i j, ∀ y ∈ q.D.patch i ∩ q.D.patch j,
      PulledAt P (q.val i j) (s, y) := mem_of_mem_nhds q.sections
  unfold ProductOne.refines FiberOne.refines
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  let a : q.D.J → q.D.J → S × C → A :=
    fun i j z => q.val i j z - p.val (r i) (r j) z
  have ha : ∀ i j, ∀ y ∈ q.D.patch i ∩ q.D.patch j,
      ∃ f : S → A, ∀ᶠ z in 𝓝 (s, y), a i j z = f z.1 := by
    intro i j y hy
    obtain ⟨u, hu⟩ := (hq i j y hy).2
    obtain ⟨v, hv⟩ := (hp (r i) (r j) y ⟨hr i hy.1, hr j hy.2⟩).2
    refine ⟨fun t => u t - v t, mem_of_superset (inter_mem hu hv) ?_⟩
    intro z hz
    change q.val i j z - p.val (r i) (r j) z = u z.1 - v z.1
    rw [show q.val i j z = u z.1 from hz.1,
      show p.val (r i) (r j) z = v z.1 from hz.2]
  have hcomp := compactCechCoboundary_iff s q.D.patch hK q.D.closed
    (P s) a ha
  constructor
  · rintro ⟨c, hc, hrel⟩
    have hs : ∀ i, ∀ y ∈ q.D.patch i, PulledAt P (c i) (s, y) :=
      mem_of_mem_nhds hc
    obtain ⟨b, hb, he⟩ := hcomp.mp ⟨c, hs, hrel⟩
    refine ⟨b, hb, ?_⟩
    intro i j y hy f g u v hf hg hu hv
    have eu : u =ᶠ[𝓝 s] (fun t => q.val i j (t, y)) :=
      Germ.coe_eq.mp hu
    have ev : v =ᶠ[𝓝 s] (fun t => p.val (r i) (r j) (t, y)) :=
      Germ.coe_eq.mp hv
    refine Eq.trans ?_ (he i j y hy f g hf hg)
    unfold verticalGerm
    apply Germ.coe_eq.mpr
    refine mem_of_superset (inter_mem eu ev) ?_
    intro t ht
    change u t - v t = q.val i j (t, y) - p.val (r i) (r j) (t, y)
    rw [show u t = q.val i j (t, y) from ht.1,
      show v t = p.val (r i) (r j) (t, y) from ht.2]
  · rintro ⟨b, hb, he⟩
    obtain ⟨c, hc, hrel⟩ := hcomp.mpr ⟨b, hb,
      fun i j y hy f g hf hg => he i j y hy f g
        (fun t => q.val i j (t, y)) (fun t => p.val (r i) (r j) (t, y))
        hf hg rfl rfl⟩
    refine ⟨c, ?_, hrel⟩
    apply Filter.eventually_all.mpr
    intro i
    apply compactSliceUniform s (hK i) {z : S × C | PulledAt P (c i) z}
    intro y hy
    exact pulledAt_eventually s P hP (c i) y (hc i y hy)

/-- Restriction on the quotient generated by refinement and coboundary
moves. -/
def restrictCechHOne (hP : BaseGermsLocal s P) :
    ProductCechHOne C s P → FiberCechHOne C s P :=
  Quot.lift (fun p : ProductOne C s P =>
    Quot.mk FiberOne.refines (p.toFiber hP)) (by
      intro p q h
      exact Quot.sound ((ProductOne.refines_iff_toFiber hP p q).mp h))

/-- Li–Sheng, Theorem 6.32, rank-one case. Restricting product Čech
classes to the fiber with coefficients in base germs is bijective.
The inverse is obtained by lifting representatives. Reflection of the
refinement relation proves independence of the choices of lifts. -/
theorem restrictCechHOne_bijective (hP : BaseGermsLocal s P)
    (hzero : P s (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A)) :
    Function.Bijective (restrictCechHOne (C := C) hP) := by
  classical
  have hsur : ∀ q : FiberOne C s P, ∃ p : ProductOne C s P,
      p.toFiber hP = q := ProductOne.toFiber_surjective hP
  choose lift hlift using hsur
  let inv : FiberCechHOne C s P → ProductCechHOne C s P :=
    Quot.lift (fun q : FiberOne C s P => Quot.mk ProductOne.refines (lift q)) (by
      intro q r h
      apply Quot.sound
      apply (ProductOne.refines_iff_toFiber hP (lift q) (lift r)).mpr
      rw [hlift q, hlift r]
      exact h)
  have hleft : Function.LeftInverse inv (restrictCechHOne (C := C) hP) := by
    intro x
    refine Quot.inductionOn x ?_
    intro p
    change Quot.mk ProductOne.refines (lift (p.toFiber hP)) =
      Quot.mk ProductOne.refines p
    apply Quot.sound
    apply (ProductOne.refines_iff_toFiber hP (lift (p.toFiber hP)) p).mpr
    rw [hlift (p.toFiber hP)]
    exact FiberOne.refines_refl hzero _
  have hright : Function.RightInverse inv (restrictCechHOne (C := C) hP) := by
    intro x
    refine Quot.inductionOn x ?_
    intro q
    change Quot.mk FiberOne.refines ((lift q).toFiber hP) =
      Quot.mk FiberOne.refines q
    rw [hlift q]
  exact ⟨hleft.injective, hright.surjective⟩

end ComplexFiberBundle.Geometry.PeriodMaps

namespace ComplexFiberBundle.Geometry.PeriodMaps

universe u v w

/-- Li–Sheng, Theorem 6.32, rank-one comparison. A finite-valued
representative of a degree-one class near the diagonal. The iterated
neighborhood condition expresses agreement of local potentials modulo
locally constant functions. -/
def diagonalCocycles (R : Type u) (C : Type v) (M : Type w)
    [CommRing R] [TopologicalSpace C] [AddCommGroup M] [Module R M] :
    Submodule R (C × C → M) where
  carrier := {a | (Set.range a).Finite ∧
    ∀ x : C, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
      a (x,z) = a (x,y) + a (y,z)}
  zero_mem' := by
    constructor
    · refine (Set.finite_singleton (0 : M)).subset ?_
      rintro _ ⟨p,rfl⟩
      exact rfl
    · intro x
      exact Eventually.of_forall (fun y => Eventually.of_forall
        (fun z => (zero_add (0 : M)).symm))
  add_mem' := by
    intro a b ha hb
    constructor
    · refine ((ha.1.prod hb.1).image (fun p : M × M => p.1 + p.2)).subset ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨(a p,b p), ⟨⟨p,rfl⟩,⟨p,rfl⟩⟩,rfl⟩
    · intro x
      refine ((ha.2 x).and (hb.2 x)).mono ?_
      intro y hy
      refine (hy.1.and hy.2).mono ?_
      intro z hz
      change a (x,z) + b (x,z) =
        (a (x,y) + b (x,y)) + (a (y,z) + b (y,z))
      rw [hz.1,hz.2,add_add_add_comm]
  smul_mem' := by
    intro r a ha
    constructor
    · refine (ha.1.image (fun m : M => r • m)).subset ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨a p,⟨p,rfl⟩,rfl⟩
    · intro x
      refine (ha.2 x).mono ?_
      intro y hy
      refine hy.mono ?_
      intro z hz
      change r • a (x,z) = r • a (x,y) + r • a (y,z)
      rw [hz,smul_add]

/-- Choosing a patch at each point turns a Čech cocycle into a
diagonal cocycle. Values outside the chosen patch are immaterial.
Compactness makes the image finite even for disconnected overlaps. -/
theorem CompactCechCover.diagonal_mem
    {C : Type v} [TopologicalSpace C] [CompactSpace C]
    {M : Type w} [AddCommGroup M]
    (D : CompactCechCover C) (r : C → D.J)
    (hr : ∀ x, x ∈ interior (D.patch (r x)))
    (a : D.J → D.J → C → M)
    (ha : ∀ i j, ∀ y ∈ D.patch i ∩ D.patch j,
      ∀ᶠ z in 𝓝 y, a i j z = a i j y)
    (hc : ∀ i j k, ∀ y ∈ (D.patch i ∩ D.patch j) ∩ D.patch k,
      a i k y = a i j y + a j k y) :
    ∃ d : diagonalCocycles ℤ C M,
      ∀ x y, y ∈ D.patch (r x) → d.val (x,y) = a (r x) (r y) y := by
  classical
  letI : Finite D.J := D.finiteIndex
  let d : C × C → M := fun p =>
    if p.2 ∈ D.patch (r p.1) then a (r p.1) (r p.2) p.2 else 0
  have hd : ∀ x y, y ∈ D.patch (r x) → d (x,y) = a (r x) (r y) y := by
    intro x y hy
    exact if_pos hy
  have hfin : ∀ i j, (a i j '' (D.patch i ∩ D.patch j)).Finite := by
    intro i j
    let K := D.patch i ∩ D.patch j
    have hK : IsCompact K := ((D.closed i).inter (D.closed j)).isCompact
    let V : C → Set C := fun y => interior {z | a i j z = a i j y}
    have hcover : K ⊆ ⋃ y, V y := by
      intro y hy
      exact mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (ha i j y hy)⟩
    obtain ⟨J,hJ⟩ := hK.elim_finite_subcover V (fun _ => isOpen_interior) hcover
    refine (J.finite_toSet.image (a i j)).subset ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ hy)
    obtain ⟨hzJ,hyz⟩ := mem_iUnion.mp hz
    have he : a i j y = a i j z := interior_subset hyz
    exact ⟨z,hzJ,he.symm⟩
  have hf : (Set.range d).Finite := by
    have hu : (⋃ i, ⋃ j, a i j '' (D.patch i ∩ D.patch j)).Finite :=
      Set.finite_iUnion (fun i => Set.finite_iUnion (hfin i))
    refine (hu.insert (0 : M)).subset ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    by_cases hy : y ∈ D.patch (r x)
    · rw [hd x y hy]
      exact Set.mem_insert_of_mem _ (mem_iUnion.mpr ⟨r x,
        mem_iUnion.mpr ⟨r y,⟨y,⟨hy,interior_subset (hr y)⟩,rfl⟩⟩⟩)
    · have he : d (x,y) = 0 := if_neg hy
      rw [he]
      exact Set.mem_insert _ _
  have hloc : ∀ x : C, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
      d (x,z) = d (x,y) + d (y,z) := by
    intro x
    refine mem_of_superset (isOpen_interior.mem_nhds (hr x)) ?_
    intro y hy
    have hyx : y ∈ D.patch (r x) := interior_subset hy
    have hyy : y ∈ D.patch (r y) := interior_subset (hr y)
    have hn : D.patch (r x) ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have hm : D.patch (r y) ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp (hr y)
    refine mem_of_superset (inter_mem (inter_mem hn hm)
      (ha (r x) (r y) y ⟨hyx,hyy⟩)) ?_
    intro z hz
    change d (x,z) = d (x,y) + d (y,z)
    rw [hd x z hz.1.1,hd x y hyx,hd y z hz.1.2,
      hc (r x) (r y) (r z) z ⟨hz.1,interior_subset (hr z)⟩,
      show a (r x) (r y) z = a (r x) (r y) y from hz.2]
  exact ⟨⟨d,hf,hloc⟩,hd⟩

/-- The scalar-extension calculation on cocycles. All values of a
finite-valued cocycle lie in a finitely generated torsion-free integral
submodule. Integral coordinates in a basis preserve the cocycle relation.
The argument also covers the zero submodule and the empty space. -/
theorem diagonalCocycles_integral_decomposition
    {C : Type v} [TopologicalSpace C]
    {M : Type w} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    (a : diagonalCocycles ℤ C M) :
    ∃ (n : ℕ) (e : Fin n → M) (z : Fin n → diagonalCocycles ℤ C ℤ),
      ∀ p : C × C, a.val p = ∑ i, (z i).val p • e i := by
  classical
  have ha : (Set.range a.val).Finite ∧
      ∀ x : C, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
        a.val (x,z) = a.val (x,y) + a.val (y,z) := a.property
  let N : Submodule ℤ M := Submodule.span ℤ (Set.range a.val)
  letI : Module.Finite ℤ N := Module.Finite.span_of_finite ℤ ha.1
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := N)
  let c : M → N := fun m => if h : m ∈ N then ⟨m,h⟩ else 0
  have hval : ∀ p, N.subtype (c (a.val p)) = a.val p := by
    intro p
    have hp : a.val p ∈ N := Submodule.subset_span ⟨p,rfl⟩
    simp only [c,dif_pos hp,Submodule.subtype_apply]
  let f : Fin n → C × C → ℤ := fun i p => b.coord i (c (a.val p))
  have hf : ∀ i, f i ∈ diagonalCocycles ℤ C ℤ := by
    intro i
    constructor
    · refine (ha.1.image (fun m => b.coord i (c m))).subset ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨a.val p,⟨p,rfl⟩,rfl⟩
    · intro x
      refine (ha.2 x).mono ?_
      intro y hy
      refine hy.mono ?_
      intro z hz
      have he : c (a.val (x,z)) = c (a.val (x,y)) + c (a.val (y,z)) := by
        apply Subtype.ext
        change N.subtype (c (a.val (x,z))) =
          N.subtype (c (a.val (x,y)) + c (a.val (y,z)))
        rw [map_add,hval,hval,hval]
        exact hz
      change b.coord i (c (a.val (x,z))) =
        b.coord i (c (a.val (x,y))) + b.coord i (c (a.val (y,z)))
      rw [he,map_add]
  refine ⟨n,fun i => N.subtype (b i),fun i => ⟨f i,hf i⟩,?_⟩
  intro p
  calc
    a.val p = N.subtype (c (a.val p)) := (hval p).symm
    _ = N.subtype (∑ i, b.repr (c (a.val p)) i • b i) :=
      congrArg N.subtype (b.sum_repr (c (a.val p))).symm
    _ = ∑ i, f i p • N.subtype (b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact map_smul N.subtype (b.repr (c (a.val p)) i) (b i)

end ComplexFiberBundle.Geometry.PeriodMaps

namespace ComplexFiberBundle.Geometry.PeriodMaps

noncomputable section

open scoped TensorProduct

universe u v w

/-- A diagonal coboundary is locally the difference of the values of
one finite-valued potential. Its values away from the diagonal play no
role. This uses the same sign convention as the Čech coboundary. -/
def diagonalBoundaries (R : Type u) (C : Type v) (M : Type w)
    [CommRing R] [TopologicalSpace C] [AddCommGroup M] [Module R M] :
    Submodule R (diagonalCocycles R C M) where
  carrier := {a | ∃ b : C → M, (Set.range b).Finite ∧
    ∀ x : C, ∀ᶠ y in 𝓝 x, a.val (x,y) = b y - b x}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · refine (Set.finite_singleton (0 : M)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact rfl
    · intro x
      exact Eventually.of_forall (fun _ => (sub_self (0 : M)).symm)
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    refine ⟨fun x => f x + g x, ?_, ?_⟩
    · refine ((hf.prod hg).image (fun p : M × M => p.1 + p.2)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨(f x,g x),⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,rfl⟩
    · intro x
      refine ((ha x).and (hb x)).mono ?_
      intro y hy
      change a.val (x,y) + b.val (x,y) = (f y + g y) - (f x + g x)
      rw [hy.1,hy.2,sub_add_sub_comm]
  smul_mem' := by
    rintro r a ⟨f,hf,ha⟩
    refine ⟨fun x => r • f x, ?_, ?_⟩
    · refine (hf.image (fun m : M => r • m)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,rfl⟩
    · intro x
      refine (ha x).mono ?_
      intro y hy
      change r • a.val (x,y) = r • f y - r • f x
      rw [hy,smul_sub]

abbrev DiagonalHOne (R : Type u) (C : Type v) (M : Type w)
    [CommRing R] [TopologicalSpace C] [AddCommGroup M] [Module R M] :=
  (diagonalCocycles R C M) ⧸ (diagonalBoundaries R C M)

variable (R : Type u) (C : Type v) (M : Type w)
  [CommRing R] [TopologicalSpace C] [AddCommGroup M] [Module R M]

def diagonalEval (p : C × C) : diagonalCocycles R C M →ₗ[R] M where
  toFun a := a.val p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonalClass_zero_iff (a : diagonalCocycles R C M) :
    (diagonalBoundaries R C M).mkQ a = 0 ↔ a ∈ diagonalBoundaries R C M := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]

/-- Applying the coefficient map n ↦ n • m to an integral cocycle. -/
def diagonalScale (m : M) :
    diagonalCocycles ℤ C ℤ →ₗ[ℤ] diagonalCocycles R C M := by
  refine AddMonoidHom.toIntLinearMap
    { toFun := fun z => ⟨fun p => z.val p • m, ?_⟩
      map_zero' := ?_
      map_add' := ?_ }
  · have hz : (Set.range z.val).Finite ∧
        ∀ x : C, ∀ᶠ y in 𝓝 x, ∀ᶠ t in 𝓝 y,
          z.val (x,t) = z.val (x,y) + z.val (y,t) := z.property
    constructor
    · refine (hz.1.image (fun n : ℤ => n • m)).subset ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨z.val p,⟨p,rfl⟩,rfl⟩
    · intro x
      refine (hz.2 x).mono ?_
      intro y hy
      refine hy.mono ?_
      intro t ht
      change z.val (x,t) • m = z.val (x,y) • m + z.val (y,t) • m
      rw [ht,add_smul]
  · apply Subtype.ext
    funext p
    exact zero_smul ℤ m
  · intro a b
    apply Subtype.ext
    funext p
    exact add_smul (a.val p) (b.val p) m

/-- The coefficient map descends through the actual coboundary
submodule, including when the coefficient m is zero. -/
def diagonalScaleClass (m : M) :
    DiagonalHOne ℤ C ℤ →ₗ[ℤ] DiagonalHOne R C M := by
  refine (diagonalBoundaries ℤ C ℤ).liftQ
    (((diagonalBoundaries R C M).mkQ.restrictScalars ℤ).comp
      (diagonalScale R C M m)) ?_
  intro z hz
  rw [LinearMap.mem_ker]
  change (diagonalBoundaries R C M).mkQ (diagonalScale R C M m z) = 0
  apply (diagonalClass_zero_iff R C M _).mpr
  obtain ⟨f,hf,he⟩ := hz
  refine ⟨fun x => f x • m, ?_, ?_⟩
  · refine (hf.image (fun n : ℤ => n • m)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,⟨x,rfl⟩,rfl⟩
  · intro x
    refine (he x).mono ?_
    intro y hy
    change z.val (x,y) • m = f y • m - f x • m
    rw [hy,sub_smul]

def diagonalPairing :
    M →ₗ[ℤ] DiagonalHOne ℤ C ℤ →ₗ[ℤ] DiagonalHOne R C M := by
  refine AddMonoidHom.toIntLinearMap
    { toFun := diagonalScaleClass R C M
      map_zero' := ?_
      map_add' := ?_ }
  · apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
    change (diagonalBoundaries R C M).mkQ (diagonalScale R C M 0 z) = 0
    have h : diagonalScale R C M 0 z = 0 := by
      apply Subtype.ext
      funext p
      exact smul_zero (z.val p)
    rw [h,map_zero]
  · intro m n
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
    change (diagonalBoundaries R C M).mkQ (diagonalScale R C M (m+n) z) =
      (diagonalBoundaries R C M).mkQ (diagonalScale R C M m z) +
      (diagonalBoundaries R C M).mkQ (diagonalScale R C M n z)
    rw [← map_add]
    apply congrArg (diagonalBoundaries R C M).mkQ
    apply Subtype.ext
    funext p
    exact smul_add (z.val p) m n

/-- The canonical tensor map, with the coefficient factor on the left. -/
def diagonalTensor :
    M ⊗[ℤ] DiagonalHOne ℤ C ℤ →ₗ[ℤ] DiagonalHOne R C M :=
  TensorProduct.lift (diagonalPairing R C M)

theorem diagonalTensor_tmul (m : M) (z : diagonalCocycles ℤ C ℤ) :
    diagonalTensor R C M (m ⊗ₜ[ℤ] (diagonalBoundaries ℤ C ℤ).mkQ z) =
      (diagonalBoundaries R C M).mkQ (diagonalScale R C M m z) := by
  rfl

/-- A tensor can be written using integral cocycle representatives.
A pure tensor with zero coefficient also represents zero. -/
theorem diagonalTensor_sum_repr
    (x : M ⊗[ℤ] DiagonalHOne ℤ C ℤ) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → M)
      (z : ι → diagonalCocycles ℤ C ℤ),
      x = ∑ i, m i ⊗ₜ[ℤ] (diagonalBoundaries ℤ C ℤ).mkQ (z i) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul m x =>
    obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
    exact ⟨Unit, inferInstance, fun _ => m, fun _ => z, by simp⟩
  | add x y hx hy =>
    obtain ⟨ι,hi,m,z,rfl⟩ := hx
    obtain ⟨κ,hk,n,w,rfl⟩ := hy
    letI : Fintype ι := hi
    letI : Fintype κ := hk
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim m n, Sum.elim z w, ?_⟩
    rw [Fintype.sum_sum_type] <;> rfl

variable [Module.IsTorsionFree ℤ M]

/-- Injectivity on finite sums. Include the potential as well as all
tensor coefficients in a single finite free integral submodule. Taking
its coordinates turns the coboundary equation into integral coboundary
equations, so each coordinate contributes zero to the tensor. -/
theorem diagonalTensor_sum_zero {ι : Type} [Fintype ι]
    (m : ι → M) (z : ι → diagonalCocycles ℤ C ℤ)
    (h : (∑ i, diagonalScale R C M (m i) (z i)) ∈
      diagonalBoundaries R C M) :
    (∑ i, m i ⊗ₜ[ℤ] (diagonalBoundaries ℤ C ℤ).mkQ (z i)) = 0 := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let N : Submodule ℤ M := Submodule.span ℤ (Set.range m ∪ Set.range f)
  letI : Module.Finite ℤ N :=
    Module.Finite.span_of_finite ℤ ((Set.finite_range m).union hf)
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := N)
  let c : M → N := fun t => if ht : t ∈ N then ⟨t,ht⟩ else 0
  have hm : ∀ i, N.subtype (c (m i)) = m i := by
    intro i
    have hi : m i ∈ N := Submodule.subset_span (Or.inl ⟨i,rfl⟩)
    simp only [c,dif_pos hi,Submodule.subtype_apply]
  have hfv : ∀ x, N.subtype (c (f x)) = f x := by
    intro x
    have hx : f x ∈ N := Submodule.subset_span (Or.inr ⟨x,rfl⟩)
    simp only [c,dif_pos hx,Submodule.subtype_apply]
  have hcoord : ∀ j : Fin n,
      (∑ i, b.coord j (c (m i)) • z i) ∈ diagonalBoundaries ℤ C ℤ := by
    intro j
    refine ⟨fun x => b.coord j (c (f x)), ?_, ?_⟩
    · refine (hf.image (fun t => b.coord j (c t))).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨f x,⟨x,rfl⟩,rfl⟩
    · intro x
      refine (he x).mono ?_
      intro y hy
      change diagonalEval R C M (x,y)
        (∑ i, diagonalScale R C M (m i) (z i)) = f y - f x at hy
      rw [map_sum] at hy
      have hN : (∑ i, (z i).val (x,y) • c (m i)) = c (f y) - c (f x) := by
        apply Subtype.ext
        change N.subtype (∑ i, (z i).val (x,y) • c (m i)) =
          N.subtype (c (f y) - c (f x))
        rw [map_sum,map_sub,hfv,hfv,← hy]
        apply Finset.sum_congr rfl
        intro i _
        exact (map_smul N.subtype ((z i).val (x,y)) (c (m i))).trans
          (congrArg (fun t : M => (z i).val (x,y) • t) (hm i))
      change diagonalEval ℤ C ℤ (x,y) (∑ i, b.coord j (c (m i)) • z i) =
        b.coord j (c (f y)) - b.coord j (c (f x))
      rw [map_sum,← map_sub,← hN,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,map_smul]
      change b.coord j (c (m i)) * (z i).val (x,y) =
        (z i).val (x,y) * b.coord j (c (m i))
      exact mul_comm _ _
  have hexp : ∀ i, (∑ j, b.coord j (c (m i)) • N.subtype (b j)) = m i := by
    intro i
    calc
      _ = N.subtype (∑ j, b.repr (c (m i)) j • b j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (map_smul N.subtype (b.repr (c (m i)) j) (b j)).symm
      _ = m i := by rw [b.sum_repr,hm]
  calc
    _ = ∑ i, ∑ j, N.subtype (b j) ⊗ₜ[ℤ]
        (diagonalBoundaries ℤ C ℤ).mkQ (b.coord j (c (m i)) • z i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul,← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,hexp]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← TensorProduct.tmul_sum,← map_sum,
        (diagonalClass_zero_iff ℤ C ℤ _).mpr (hcoord j),TensorProduct.tmul_zero]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
rank-one case. Scalar extension commutes with degree-one cohomology in
the finite-valued diagonal presentation. The forward map is induced by
the integral coefficient maps n ↦ n • m. The proof only uses integral
torsion-freeness of the coefficient module. -/
theorem diagonalTensor_bijective :
    Function.Bijective (diagonalTensor R C M) := by
  classical
  have hsum : ∀ {ι : Type} [Fintype ι] (m : ι → M)
      (z : ι → diagonalCocycles ℤ C ℤ),
      diagonalTensor R C M
        (∑ i, m i ⊗ₜ[ℤ] (diagonalBoundaries ℤ C ℤ).mkQ (z i)) =
      (diagonalBoundaries R C M).mkQ
        (∑ i, diagonalScale R C M (m i) (z i)) := by
    intro ι _ m z
    simp only [map_sum,diagonalTensor_tmul]
  constructor
  · have hker : ∀ x, diagonalTensor R C M x = 0 → x = 0 := by
      intro x hx
      obtain ⟨ι,hi,m,z,rfl⟩ := diagonalTensor_sum_repr C M x
      letI : Fintype ι := hi
      rw [hsum] at hx
      exact diagonalTensor_sum_zero R C M m z
        ((diagonalClass_zero_iff R C M _).mp hx)
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,hxy,sub_self]
  · intro x
    obtain ⟨a,rfl⟩ := (diagonalBoundaries R C M).mkQ_surjective x
    let a' : diagonalCocycles ℤ C M := ⟨a.val,a.property⟩
    obtain ⟨n,e,z,he⟩ := diagonalCocycles_integral_decomposition a'
    refine ⟨∑ i, e i ⊗ₜ[ℤ] (diagonalBoundaries ℤ C ℤ).mkQ (z i), ?_⟩
    rw [hsum]
    apply congrArg (diagonalBoundaries R C M).mkQ
    apply Subtype.ext
    funext p
    change diagonalEval R C M p (∑ i, diagonalScale R C M (e i) (z i)) = a.val p
    rw [map_sum]
    exact (he p).symm

end

end ComplexFiberBundle.Geometry.PeriodMaps


namespace ComplexFiberBundle.Geometry.PeriodMaps

noncomputable section

universe u v w d l

variable {S : Type u} {A : Type w} [TopologicalSpace S] [AddCommGroup A]
  {s : S} {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : Type d} [AddCommGroup M]
  {C : Type v} [TopologicalSpace C]
  {R : Type l} [CommRing R] [Module R M]

/-- Coordinates for the additive group of allowed base germs. The
addition law is stated on representatives, as in `FiberOne`. -/
structure GermCoordinates (s : S) (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (M : Type d) [AddCommGroup M] where
  write : M → Germ (𝓝 s) A
  inj : Function.Injective write
  allowed : ∀ m, P s (write m)
  onto : ∀ q, P s q → ∃ m, write m = q
  add_rep : ∀ m n (f g : S → A),
    (↑f : Germ (𝓝 s) A) = write m → (↑g : Germ (𝓝 s) A) = write n →
    (↑(fun t => f t + g t) : Germ (𝓝 s) A) = write (m + n)

namespace GermCoordinates

variable (E : GermCoordinates s P M)

def read (q : Germ (𝓝 s) A) : M := by
  classical
  exact if h : P s q then Classical.choose (E.onto q h) else 0

theorem write_read (q : Germ (𝓝 s) A) (h : P s q) : E.write (E.read q) = q := by
  classical
  unfold read
  rw [dif_pos h]
  exact Classical.choose_spec (E.onto q h)

theorem representative (m : M) : ∃ f : S → A, (↑f : Germ (𝓝 s) A) = E.write m := by
  generalize E.write m = q
  induction q using Quotient.inductionOn with
  | _ f => exact ⟨f,rfl⟩

theorem sub_rep (m n : M) (f g : S → A)
    (hf : (↑f : Germ (𝓝 s) A) = E.write m)
    (hg : (↑g : Germ (𝓝 s) A) = E.write n) :
    (↑(fun t => f t - g t) : Germ (𝓝 s) A) = E.write (m - n) := by
  obtain ⟨h,hh⟩ := E.representative (m - n)
  have he := E.add_rep (m - n) n h g hh hg
  rw [sub_add_cancel,← hf] at he
  rw [← hh]
  apply Germ.coe_eq.mpr
  refine (Germ.coe_eq.mp he).mono ?_
  intro t ht
  change f t - g t = h t
  exact sub_eq_iff_eq_add.mpr ht.symm

end GermCoordinates

/-- A diagonal representative has a potential on each patch interior.
The differences of these potentials recover the original Čech cocycle. -/
def FiberOne.Presents (p : FiberOne C s P) (E : GermCoordinates s P M)
    (a : diagonalCocycles R C M) : Prop :=
  ∃ u : p.D.J → C → M,
    (∀ i, ∀ x ∈ interior (p.D.patch i), ∀ᶠ y in 𝓝 x,
      a.val (x,y) = u i y - u i x) ∧
    ∀ i j, ∀ x ∈ interior (p.D.patch i) ∩ interior (p.D.patch j),
      E.write (u i x - u j x) = p.val i j x

/-- On a compact space every potential for a finite-valued diagonal
cocycle has finite image. This also applies to differences of cocycles. -/
theorem finite_range_of_diagonal_potential [CompactSpace C]
    (a : diagonalCocycles R C M) (f : C → M)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, a.val (x,y) = f y - f x) :
    (Set.range f).Finite := by
  classical
  let V : C → Set C := fun x => interior {y | a.val (x,y) = f y - f x}
  have hc : (Set.univ : Set C) ⊆ ⋃ x, V x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (h x)⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => isOpen_interior) hc
  have ha : (Set.range a.val).Finite := a.property.1
  refine ((ha.prod (J.finite_toSet.image f)).image
    (fun p : M × M => p.1 + p.2)).subset ?_
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hJ (Set.mem_univ y))
  obtain ⟨hxJ,hy⟩ := mem_iUnion.mp hx
  have he : a.val (x,y) = f y - f x := interior_subset hy
  refine ⟨(a.val (x,y),f x),⟨⟨(x,y),rfl⟩,⟨x,hxJ,rfl⟩⟩,?_⟩
  exact (congrArg (fun m => m + f x) he).trans (sub_add_cancel _ _)

private theorem swap_differences {a b c d : M} (h : a - b = c - d) :
    a - c = b - d := by
  apply sub_eq_zero.mp
  rw [show a - c - (b - d) = a - b - (c - d) by
    simp only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm],
    h,sub_self]

variable [CompactSpace C]

/-- Li–Sheng, Theorem 6.32, rank-one case. Choosing an interior
patch at each point gives a diagonal representative. The finite-image
argument uses the whole closed overlaps, even when disconnected. -/
theorem FiberOne.exists_presentation (p : FiberOne C s P)
    (E : GermCoordinates s P M) (R : Type l) [CommRing R] [Module R M] :
    ∃ a : diagonalCocycles R C M, p.Presents E a := by
  classical
  choose r hr using p.D.cover
  let b : p.D.J → p.D.J → C → M := fun i j x => E.read (p.val i j x)
  have hw : ∀ i j, ∀ x ∈ p.D.patch i ∩ p.D.patch j,
      E.write (b i j x) = p.val i j x := by
    intro i j x hx
    exact E.write_read _ (p.sections i j x hx).1
  have hb : ∀ i j, ∀ x ∈ p.D.patch i ∩ p.D.patch j,
      ∀ᶠ y in 𝓝 x, b i j y = b i j x := by
    intro i j x hx
    exact (p.sections i j x hx).2.mono (fun _ h => congrArg E.read h)
  have hc : ∀ i j k, ∀ x ∈ (p.D.patch i ∩ p.D.patch j) ∩ p.D.patch k,
      b i k x = b i j x + b j k x := by
    intro i j k x hx
    obtain ⟨f,g,hf,hg,hfg⟩ := p.cocycle i j k x hx
    apply E.inj
    rw [hw i k x ⟨hx.1.1,hx.2⟩,← hfg]
    exact E.add_rep _ _ f g (hf.trans (hw i j x hx.1).symm)
      (hg.trans (hw j k x ⟨hx.1.2,hx.2⟩).symm)
  obtain ⟨a,ha⟩ := p.D.diagonal_mem r hr b hb hc
  let u : p.D.J → C → M := fun i x => b i (r x) x
  refine ⟨⟨a.val,a.property⟩,u,?_,?_⟩
  · intro i x hx
    have hxi : x ∈ p.D.patch i := interior_subset hx
    have hxr : x ∈ p.D.patch (r x) := interior_subset (hr x)
    refine mem_of_superset (inter_mem
      (inter_mem (mem_interior_iff_mem_nhds.mp hx)
        (mem_interior_iff_mem_nhds.mp (hr x))) (hb i (r x) x ⟨hxi,hxr⟩)) ?_
    intro y hy
    change a.val (x,y) = b i (r y) y - b i (r x) x
    rw [ha x y hy.1.2,hc i (r x) (r y) y ⟨hy.1,interior_subset (hr y)⟩,
      show b i (r x) y = b i (r x) x from hy.2,add_sub_cancel_left]
  · intro i j x hx
    have hij : x ∈ p.D.patch i ∩ p.D.patch j :=
      ⟨interior_subset hx.1,interior_subset hx.2⟩
    change E.write (b i (r x) x - b j (r x) x) = p.val i j x
    rw [hc i j (r x) x ⟨hij,interior_subset (hr x)⟩,add_sub_cancel_right]
    exact hw i j x hij

/-- An elementary refinement with a coboundary changes diagonal
representatives by a single global potential. -/
theorem FiberOne.presentation_eq_of_refines
    {p q : FiberOne C s P} (E : GermCoordinates s P M)
    {a b : diagonalCocycles R C M}
    (hp : p.Presents E a) (hq : q.Presents E b) (h : p.refines q) :
    (diagonalBoundaries R C M).mkQ a = (diagonalBoundaries R C M).mkQ b := by
  classical
  obtain ⟨u,hu,huv⟩ := hp
  obtain ⟨v,hv,hvv⟩ := hq
  obtain ⟨r,hr,c,hc,he⟩ := h
  let B : q.D.J → C → M := fun i x => E.read (c i x)
  have hw : ∀ i, ∀ x ∈ q.D.patch i, E.write (B i x) = c i x :=
    fun i x hx => E.write_read _ (hc i x hx).1
  have hi : ∀ i, interior (q.D.patch i) ⊆ interior (p.D.patch (r i)) :=
    fun i => interior_mono (hr i)
  let F : q.D.J → C → M := fun i x => v i x - u (r i) x + B i x
  have hagree : ∀ i j, ∀ x ∈ interior (q.D.patch i) ∩ interior (q.D.patch j),
      F i x = F j x := by
    intro i j x hx
    have hx' : x ∈ q.D.patch i ∩ q.D.patch j :=
      ⟨interior_subset hx.1,interior_subset hx.2⟩
    obtain ⟨f,hf⟩ := E.representative (B i x)
    obtain ⟨g,hg⟩ := E.representative (B j x)
    obtain ⟨w,hw'⟩ := E.representative (v i x - v j x)
    obtain ⟨z,hz⟩ := E.representative (u (r i) x - u (r j) x)
    have hdiff : (v i x - v j x) - (u (r i) x - u (r j) x) = B j x - B i x := by
      apply E.inj
      rw [← E.sub_rep _ _ w z hw' hz,← E.sub_rep _ _ g f hg hf]
      exact he i j x hx' f g w z (hf.trans (hw i x hx'.1))
        (hg.trans (hw j x hx'.2)) (hw'.trans (hvv i j x hx))
        (hz.trans (huv (r i) (r j) x ⟨hi i hx.1,hi j hx.2⟩))
    apply sub_eq_zero.mp
    rw [show F i x - F j x =
        ((v i x - v j x) - (u (r i) x - u (r j) x)) - (B j x - B i x) by
      simp only [F,sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm],
      hdiff,sub_self]
  choose k hk using q.D.cover
  let f : C → M := fun x => F (k x) x
  have hpot : ∀ x, ∀ᶠ y in 𝓝 x, (b - a).val (x,y) = f y - f x := by
    intro x
    let i := k x
    have hx : x ∈ interior (q.D.patch i) := hk x
    refine mem_of_superset (inter_mem
      (inter_mem (isOpen_interior.mem_nhds hx) (hc i x (interior_subset hx)).2)
      (inter_mem (hv i x hx) (hu (r i) x (hi i hx)))) ?_
    intro y hy
    have hfy : f y = F i y := hagree (k y) i y ⟨hk y,hy.1.1⟩
    have hBy : B i y = B i x := congrArg E.read hy.1.2
    change b.val (x,y) - a.val (x,y) = f y - F i x
    rw [hfy,show b.val (x,y) = v i y - v i x from hy.2.1,
      show a.val (x,y) = u (r i) y - u (r i) x from hy.2.2]
    unfold F
    rw [hBy,add_sub_add_right_eq_sub]
    simp only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (diagonalClass_zero_iff R C M _).mpr
    ⟨f,finite_range_of_diagonal_potential (b - a) f hpot,hpot⟩

/-- Potentials on closed patches define a Čech cocycle by taking
pairwise differences. Its local constancy follows from the common
near-diagonal differences. -/
def potentialFiberOne (E : GermCoordinates s P M) (D : CompactCechCover C)
    (a : diagonalCocycles R C M) (u : D.J → C → M)
    (hu : ∀ i, ∀ x ∈ D.patch i, ∀ᶠ y in 𝓝 x, a.val (x,y) = u i y - u i x) :
    FiberOne C s P where
  D := D
  val i j x := E.write (u i x - u j x)
  sections := by
    intro i j x hx
    refine ⟨E.allowed _,((hu i x hx.1).and (hu j x hx.2)).mono ?_⟩
    intro y hy
    exact congrArg E.write (swap_differences (hy.1.symm.trans hy.2))
  cocycle := by
    intro i j k x hx
    obtain ⟨f,hf⟩ := E.representative (u i x - u j x)
    obtain ⟨g,hg⟩ := E.representative (u j x - u k x)
    refine ⟨f,g,hf,hg,?_⟩
    rw [E.add_rep _ _ f g hf hg,sub_add_sub_cancel]

/-- A common refinement carrying potentials for a cohomologous
diagonal cocycle is related by an explicit zero-cochain. -/
theorem potentialFiberOne_refines (E : GermCoordinates s P M)
    (D : CompactCechCover C) (a : diagonalCocycles R C M) (u : D.J → C → M)
    (hu : ∀ i, ∀ x ∈ D.patch i, ∀ᶠ y in 𝓝 x, a.val (x,y) = u i y - u i x)
    (p : FiberOne C s P) (b : diagonalCocycles R C M)
    (hp : p.Presents E b) (r : D.J → p.D.J)
    (hr : ∀ i, D.patch i ⊆ interior (p.D.patch (r i)))
    (he : (diagonalBoundaries R C M).mkQ a = (diagonalBoundaries R C M).mkQ b) :
    p.refines (potentialFiberOne E D a u hu) := by
  obtain ⟨v,hv,hvv⟩ := hp
  have hzero : (diagonalBoundaries R C M).mkQ (b - a) = 0 := by
    rw [map_sub,he,sub_self]
  obtain ⟨f,_,hf⟩ := (diagonalClass_zero_iff R C M _).mp hzero
  let c : D.J → C → M := fun i x => v (r i) x - u i x - f x
  refine ⟨r,fun i => (hr i).trans interior_subset,
    fun i x => E.write (c i x),?_,?_⟩
  · intro i x hx
    refine ⟨E.allowed _,((hf x).and ((hv (r i) x (hr i hx)).and (hu i x hx))).mono ?_⟩
    intro y hy
    have hdiff : (v (r i) y - u i y) - (v (r i) x - u i x) = f y - f x := by
      rw [show (v (r i) y - u i y) - (v (r i) x - u i x) =
          (v (r i) y - v (r i) x) - (u i y - u i x) by
        simp only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm],
        ← hy.2.1,← hy.2.2]
      exact hy.1
    exact congrArg E.write (swap_differences hdiff)
  · intro i j x hx g h z w hg hh hz hw
    have hw' : (↑w : Germ (𝓝 s) A) = E.write (v (r i) x - v (r j) x) :=
      hw.trans (hvv (r i) (r j) x ⟨hr i hx.1,hr j hx.2⟩).symm
    have hz' : (↑z : Germ (𝓝 s) A) = E.write (u i x - u j x) := hz
    change (↑g : Germ (𝓝 s) A) = E.write (c i x) at hg
    change (↑h : Germ (𝓝 s) A) = E.write (c j x) at hh
    rw [E.sub_rep _ _ z w hz' hw',E.sub_rep _ _ h g hh hg]
    apply congrArg E.write
    unfold c
    rw [sub_sub_sub_cancel_right]
    simp only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm]

variable [RegularSpace C]

/-- Equality of diagonal classes is detected on a common closed
refinement subordinate to both covers of interiors. -/
theorem FiberOne.class_eq_of_presentation_eq
    {p q : FiberOne C s P} (E : GermCoordinates s P M)
    {a b : diagonalCocycles R C M}
    (hp : p.Presents E a) (hq : q.Presents E b)
    (he : (diagonalBoundaries R C M).mkQ a = (diagonalBoundaries R C M).mkQ b) :
    Quot.mk FiberOne.refines p = Quot.mk FiberOne.refines q := by
  classical
  let V : p.D.J × q.D.J → Set C := fun ij =>
    interior (p.D.patch ij.1) ∩ interior (q.D.patch ij.2)
  have hV : ∀ x : C, ∃ ij, V ij ∈ 𝓝 x := by
    intro x
    obtain ⟨i,hi⟩ := p.D.cover x
    obtain ⟨j,hj⟩ := q.D.cover x
    exact ⟨(i,j),inter_mem (isOpen_interior.mem_nhds hi) (isOpen_interior.mem_nhds hj)⟩
  obtain ⟨D⟩ := existsClosedCechRefinement V hV
  have h₁ : ∀ i, D.patch i ⊆ interior (p.D.patch (D.index i).1) :=
    fun i _ h => (D.sub i h).1
  have h₂ : ∀ i, D.patch i ⊆ interior (q.D.patch (D.index i).2) :=
    fun i _ h => (D.sub i h).2
  obtain ⟨u,hu,hval⟩ := hp
  let w : D.J → C → M := fun i => u (D.index i).1
  have hw : ∀ i, ∀ x ∈ D.patch i, ∀ᶠ y in 𝓝 x, a.val (x,y) = w i y - w i x :=
    fun i x hx => hu _ x (h₁ i hx)
  have hpr := potentialFiberOne_refines E D.toCover a w hw p a
    ⟨u,hu,hval⟩ (fun i => (D.index i).1) h₁ rfl
  have hqr := potentialFiberOne_refines E D.toCover a w hw q b hq
    (fun i => (D.index i).2) h₂ he
  exact (Quot.sound hpr).trans (Quot.sound hqr).symm

/-- Every diagonal cocycle gives Čech potentials on finitely many
closed neighborhoods. The iterated neighborhood condition supplies
the required cover directly. -/
theorem diagonal_exists_presentation (E : GermCoordinates s P M)
    (a : diagonalCocycles R C M) : ∃ p : FiberOne C s P, p.Presents E a := by
  classical
  let V : C → Set C := fun x => {y | ∀ᶠ z in 𝓝 y,
    a.val (x,z) = a.val (x,y) + a.val (y,z)}
  have hV : ∀ x : C, ∃ i, V i ∈ 𝓝 x := fun x => ⟨x,a.property.2 x⟩
  obtain ⟨D⟩ := existsClosedCechRefinement V hV
  let u : D.J → C → M := fun i x => a.val (D.index i,x)
  have hu : ∀ i, ∀ x ∈ D.patch i, ∀ᶠ y in 𝓝 x, a.val (x,y) = u i y - u i x := by
    intro i x hx
    have h : ∀ᶠ y in 𝓝 x, a.val (D.index i,y) =
        a.val (D.index i,x) + a.val (x,y) := D.sub i hx
    refine h.mono ?_
    intro y hy
    change a.val (x,y) = a.val (D.index i,y) - a.val (D.index i,x)
    rw [hy,add_sub_cancel_left]
  refine ⟨potentialFiberOne E D.toCover a u hu,u,?_,?_⟩
  · intro i x hx
    exact hu i x (interior_subset hx)
  · intro i j x hx
    rfl

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
rank-one comparison. The quotient by Čech refinements and coboundaries
is canonically identified with the diagonal quotient. The final formula
specifies the identification on every compatible system of potentials. -/
theorem fiberCechDiagonalEquiv_exists (E : GermCoordinates s P M)
    (C : Type v) [TopologicalSpace C] [CompactSpace C] [RegularSpace C]
    (R : Type l) [CommRing R] [Module R M] :
    ∃ e : FiberCechHOne C s P ≃ DiagonalHOne R C M,
      ∀ (p : FiberOne C s P) (a : diagonalCocycles R C M), p.Presents E a →
        e (Quot.mk FiberOne.refines p) = (diagonalBoundaries R C M).mkQ a := by
  classical
  choose d hd using (fun p : FiberOne C s P => p.exists_presentation E R)
  let f : FiberCechHOne C s P → DiagonalHOne R C M :=
    Quot.lift (fun p => (diagonalBoundaries R C M).mkQ (d p)) (by
      intro p q h
      exact FiberOne.presentation_eq_of_refines E (hd p) (hd q) h)
  have hzero : P s (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A) := by
    obtain ⟨g,hg⟩ := E.representative 0
    have h := E.sub_rep 0 0 g g hg hg
    have he : (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A) = E.write (0 - 0) := by
      rw [← h]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall (fun t => (sub_self (g t)).symm)
    rw [he]
    exact E.allowed _
  have hformula : ∀ (p : FiberOne C s P) (a : diagonalCocycles R C M),
      p.Presents E a → f (Quot.mk FiberOne.refines p) =
        (diagonalBoundaries R C M).mkQ a := by
    intro p a ha
    exact FiberOne.presentation_eq_of_refines E (hd p) ha (p.refines_refl hzero)
  have hinj : Function.Injective f := by
    intro x y
    refine Quot.inductionOn x ?_
    intro p
    refine Quot.inductionOn y ?_
    intro q he
    exact FiberOne.class_eq_of_presentation_eq E (hd p) (hd q) he
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := (diagonalBoundaries R C M).mkQ_surjective x
    obtain ⟨p,hp⟩ := diagonal_exists_presentation E a
    exact ⟨Quot.mk FiberOne.refines p,hformula p a hp⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,hformula⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps

namespace ComplexFiberBundle.Geometry.PeriodMaps

noncomputable section

open TensorProduct
open scoped TensorProduct

universe u v w

variable (C : Type v) [TopologicalSpace C]
  {R : Type u} {T : Type w} [CommRing R] [CommRing T]

/-- Postcomposition of a diagonal cocycle with a coefficient ring map.
This includes the integral coefficient inclusion and the homomorphism
on local rings induced by analytic base change. -/
def diagonalCoeffCocycle (φ : R →+* T) :
    diagonalCocycles R C R →ₗ[ℤ] diagonalCocycles T C T := by
  refine AddMonoidHom.toIntLinearMap
    { toFun := fun a => ⟨fun p => φ (a.val p), ?_⟩
      map_zero' := ?_
      map_add' := ?_ }
  · have ha : (Set.range a.val).Finite ∧
        ∀ x : C, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y,
          a.val (x,z) = a.val (x,y) + a.val (y,z) := a.property
    constructor
    · refine (ha.1.image φ).subset ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨a.val p,⟨p,rfl⟩,rfl⟩
    · intro x
      refine (ha.2 x).mono ?_
      intro y hy
      refine hy.mono ?_
      intro z hz
      change φ (a.val (x,z)) = φ (a.val (x,y)) + φ (a.val (y,z))
      rw [hz,map_add]
  · apply Subtype.ext
    funext p
    exact map_zero φ
  · intro a b
    apply Subtype.ext
    funext p
    exact map_add φ (a.val p) (b.val p)

/-- The coefficient homomorphism acts on first cohomology by applying
it to both cocycles and coboundary potentials. -/
def diagonalCoeffMap (φ : R →+* T) :
    DiagonalHOne R C R →ₗ[ℤ] DiagonalHOne T C T := by
  refine ((diagonalBoundaries R C R).restrictScalars ℤ).liftQ
    (((diagonalBoundaries T C T).mkQ.restrictScalars ℤ).comp
      (diagonalCoeffCocycle C φ)) ?_
  intro a ha
  rw [LinearMap.mem_ker]
  change (diagonalBoundaries T C T).mkQ (diagonalCoeffCocycle C φ a) = 0
  apply (diagonalClass_zero_iff T C T _).mpr
  change a ∈ diagonalBoundaries R C R at ha
  obtain ⟨f,hf,he⟩ := ha
  refine ⟨fun x => φ (f x), ?_, ?_⟩
  · refine (hf.image φ).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,⟨x,rfl⟩,rfl⟩
  · intro x
    refine (he x).mono ?_
    intro y hy
    change φ (a.val (x,y)) = φ (f y) - φ (f x)
    rw [hy,map_sub]

theorem diagonalCoeffMap_mkQ (φ : R →+* T) (a : diagonalCocycles R C R) :
    diagonalCoeffMap C φ ((diagonalBoundaries R C R).mkQ a) =
      (diagonalBoundaries T C T).mkQ (diagonalCoeffCocycle C φ a) := by
  rfl

variable (R T) [Module.IsTorsionFree ℤ R] [Module.IsTorsionFree ℤ T]

/-- Li–Sheng, Theorem 6.32, rank-one case. The scalar extension
is linear over the coefficient ring, acting on the left tensor factor. -/
def diagonalExtension :
    R ⊗[ℤ] DiagonalHOne ℤ C ℤ ≃ₗ[R] DiagonalHOne R C R := by
  let f : R ⊗[ℤ] DiagonalHOne ℤ C ℤ →ₗ[R] DiagonalHOne R C R :=
    { toFun := diagonalTensor R C R
      map_add' := fun x y => map_add (diagonalTensor R C R) x y
      map_smul' := by
        intro r x
        change diagonalTensor R C R (r • x) = r • diagonalTensor R C R x
        induction x using TensorProduct.inductionOn with
        | add x y hx hy =>
          rw [smul_add,map_add,hx,hy,map_add,smul_add]
        | tmul m x =>
          obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
          rw [TensorProduct.smul_tmul',diagonalTensor_tmul,
            diagonalTensor_tmul,← map_smul]
          apply congrArg (diagonalBoundaries R C R).mkQ
          apply Subtype.ext
          funext p
          change z.val p • (r • m) = r • (z.val p • m)
          exact smul_comm _ _ _ }
  exact LinearEquiv.ofBijective f (diagonalTensor_bijective R C R)

/-- The integral comparison is induced by n ↦ n · 1. -/
theorem diagonalExtension_tmul (r : R) (x : DiagonalHOne ℤ C ℤ) :
    diagonalExtension C R (r ⊗ₜ[ℤ] x) =
      r • diagonalCoeffMap C (algebraMap ℤ R) x := by
  obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
  change (diagonalBoundaries R C R).mkQ (diagonalScale R C R r z) =
    r • (diagonalBoundaries R C R).mkQ
      (diagonalCoeffCocycle C (algebraMap ℤ R) z)
  rw [← map_smul]
  apply congrArg (diagonalBoundaries R C R).mkQ
  apply Subtype.ext
  funext p
  change z.val p • r = r * algebraMap ℤ R (z.val p)
  exact (Algebra.smul_def (z.val p) r).trans (mul_comm _ _)

/-- The coefficient map commutes with extension of an integral class,
without any flatness hypothesis on the ring homomorphism. -/
theorem diagonalCoeffMap_extension (φ : R →+* T) (r : R)
    (x : DiagonalHOne ℤ C ℤ) :
    diagonalCoeffMap C φ (diagonalExtension C R (r ⊗ₜ[ℤ] x)) =
      diagonalExtension C T (φ r ⊗ₜ[ℤ] x) := by
  obtain ⟨z,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
  change (diagonalBoundaries T C T).mkQ
      (diagonalCoeffCocycle C φ (diagonalScale R C R r z)) =
    (diagonalBoundaries T C T).mkQ (diagonalScale T C T (φ r) z)
  apply congrArg (diagonalBoundaries T C T).mkQ
  apply Subtype.ext
  funext p
  change φ (z.val p • r) = z.val p • φ r
  rw [map_zsmul]

variable [Algebra R T]

/-- Scalar extension along a second coefficient ring, with the same
integral cohomology on both sides. -/
def diagonalBaseChange :
    T ⊗[R] DiagonalHOne R C R ≃ₗ[T] DiagonalHOne T C T :=
  ((diagonalExtension C R).symm.baseChange R T _ _).trans
    ((AlgebraTensorModule.cancelBaseChange ℤ R T T
      (DiagonalHOne ℤ C ℤ)).trans (diagonalExtension C T))

/-- The square comparing the two integral scalar extensions commutes
on the entire iterated tensor product. -/
theorem diagonalBaseChange_extension (t : T)
    (x : R ⊗[ℤ] DiagonalHOne ℤ C ℤ) :
    diagonalBaseChange C R T (t ⊗ₜ[R] diagonalExtension C R x) =
      diagonalExtension C T
        (AlgebraTensorModule.cancelBaseChange ℤ R T T
          (DiagonalHOne ℤ C ℤ) (t ⊗ₜ[R] x)) := by
  change diagonalExtension C T
      (AlgebraTensorModule.cancelBaseChange ℤ R T T
        (DiagonalHOne ℤ C ℤ)
        (t ⊗ₜ[R] (diagonalExtension C R).symm (diagonalExtension C R x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
rank-one case. The base-change equivalence acts on pure tensors by the
actual coefficient homomorphism followed by multiplication. This is
the stalk formula for the natural analytic base-change morphism. -/
theorem diagonalBaseChange_tmul (t : T) (x : DiagonalHOne R C R) :
    diagonalBaseChange C R T (t ⊗ₜ[R] x) =
      t • diagonalCoeffMap C (algebraMap R T) x := by
  obtain ⟨u,rfl⟩ := (diagonalExtension C R).surjective x
  rw [diagonalBaseChange_extension]
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [TensorProduct.tmul_add,map_add,map_add,hu,hv,map_add,map_add,smul_add]
  | tmul r x =>
    change diagonalExtension C T ((r • t) ⊗ₜ[ℤ] x) =
      t • diagonalCoeffMap C (algebraMap R T)
        (diagonalExtension C R (r ⊗ₜ[ℤ] x))
    have ht : r • t = t • algebraMap R T r :=
      (Algebra.smul_def r t).trans (mul_comm _ _)
    rw [diagonalCoeffMap_extension,← map_smul,TensorProduct.smul_tmul',ht]

end

end ComplexFiberBundle.Geometry.PeriodMaps


namespace ComplexFiberBundle.Geometry.PeriodMaps

noncomputable section

universe u v w d l m n

variable {S : Type u} {Y : Type d} {C : Type v}
  [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace C]
  {A : Type w} {B : Type l} [AddCommGroup A] [AddCommGroup B]
  {P : ∀ s : S, Germ (𝓝 s) A → Prop}
  {Q : ∀ t : Y, Germ (𝓝 t) B → Prop}
  {s : S} {t : Y}
  {R : Type m} {T : Type n} [CommRing R] [CommRing T]

/-- The zero germ is allowed in any additive germ coordinates. -/
theorem GermCoordinates.zero_allowed (E : GermCoordinates s P R) :
    P s (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A) := by
  obtain ⟨f,hf⟩ := E.representative 0
  have h := E.sub_rep 0 0 f f hf hf
  have he : (↑(fun _ : S => (0 : A)) : Germ (𝓝 s) A) = E.write (0 - 0) := by
    rw [← h]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun y => (sub_self (f y)).symm)
  rw [he]
  exact E.allowed _

/-- A map of coefficient functions over a map of bases preserves the
specified sheaves of germs. -/
def PullsBaseGerms (P : ∀ s : S, Germ (𝓝 s) A → Prop)
    (Q : ∀ t : Y, Germ (𝓝 t) B → Prop) (g : Y → S) (k : A →+ B) : Prop :=
  ∀ (t : Y) (f : S → A), P (g t) (↑f : Germ (𝓝 (g t)) A) →
    Q t (↑(fun y => k (f (g y))) : Germ (𝓝 t) B)

theorem pulledAt_pull (g : Y → S) (hg : Continuous g) (k : A →+ B)
    (hk : PullsBaseGerms P Q g k) (a : S × C → A) (t : Y) (x : C)
    (ha : PulledAt P a (g t,x)) :
    PulledAt Q (fun z : Y × C => k (a (g z.1,z.2))) (t,x) := by
  obtain ⟨hallowed,f,hf⟩ := ha
  refine ⟨hk t (fun s => a (s,x)) hallowed,
    fun y => k (f (g y)),?_⟩
  have hc : Continuous (fun z : Y × C => (g z.1,z.2)) :=
    (hg.comp continuous_fst).prodMk continuous_snd
  have ht : Tendsto (fun z : Y × C => (g z.1,z.2))
      (𝓝 (t,x)) (𝓝 (g t,x)) := hc.continuousAt
  exact (ht.eventually hf).mono (fun z hz => congrArg k hz)

/-- Pullback on actual product Čech representatives uses the map
(g,id) on the local trivialization. -/
def ProductOne.pull (g : Y → S) (hg : Continuous g) (k : A →+ B)
    (hk : PullsBaseGerms P Q g k) (p : ProductOne C (g t) P) :
    ProductOne C t Q where
  D := p.D
  val i j z := k (p.val i j (g z.1,z.2))
  sections := by
    have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
    refine (ht.eventually p.sections).mono ?_
    intro y hy i j x hx
    exact pulledAt_pull g hg k hk (p.val i j) y x (hy i j x hx)
  cocycle := by
    have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
    refine (ht.eventually p.cocycle).mono ?_
    intro y hy i j l x hx
    exact (congrArg k (hy i j l x hx)).trans (map_add k _ _)

theorem ProductOne.pull_refines (g : Y → S) (hg : Continuous g) (k : A →+ B)
    (hk : PullsBaseGerms P Q g k) {p q : ProductOne C (g t) P}
    (h : p.refines q) :
    (ProductOne.pull (t := t) g hg k hk p).refines
      (ProductOne.pull (t := t) g hg k hk q) := by
  obtain ⟨r,hr,c,hc,he⟩ := h
  have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
  refine ⟨r,hr,fun i z => k (c i (g z.1,z.2)),?_,?_⟩
  · refine (ht.eventually hc).mono ?_
    intro y hy i x hx
    exact pulledAt_pull g hg k hk (c i) y x (hy i x hx)
  · refine (ht.eventually he).mono ?_
    intro y hy i j x hx
    change k (q.val i j (g y,x)) - k (p.val (r i) (r j) (g y,x)) =
      k (c j (g y,x)) - k (c i (g y,x))
    rw [← map_sub,← map_sub,hy i j x hx]

/-- Pullback in the neighborhood colimit, defined before choosing
coordinates for either coefficient stalk. -/
def productCechPull (g : Y → S) (hg : Continuous g) (k : A →+ B)
    (hk : PullsBaseGerms P Q g k) (t : Y) :
    ProductCechHOne C (g t) P → ProductCechHOne C t Q :=
  Quot.lift (fun p : ProductOne C (g t) P =>
    Quot.mk ProductOne.refines (ProductOne.pull (t := t) g hg k hk p)) (by
      intro p q h
      exact Quot.sound (ProductOne.pull_refines (t := t) g hg k hk h))

variable [CompactSpace C] [RegularSpace C]

/-- Li–Sheng, Nonlinear harmonic bundles, proof of Theorem 6.32,
rank-one case. The neighborhood colimit is computed by the diagonal
cohomology of the fiber with values in the coefficient stalk. -/
def productCechComparison (C : Type v) [TopologicalSpace C]
    [CompactSpace C] [RegularSpace C] (hP : BaseGermsLocal s P)
    (E : GermCoordinates s P R) :
    ProductCechHOne C s P ≃ DiagonalHOne R C R :=
  (Equiv.ofBijective (restrictCechHOne (C := C) hP)
    (restrictCechHOne_bijective hP E.zero_allowed)).trans
      (Classical.choose (fiberCechDiagonalEquiv_exists E C R))

theorem productCechComparison_mk (hP : BaseGermsLocal s P)
    (E : GermCoordinates s P R) (p : ProductOne C s P)
    (a : diagonalCocycles R C R) (ha : (p.toFiber hP).Presents E a) :
    productCechComparison C hP E (Quot.mk ProductOne.refines p) =
      (diagonalBoundaries R C R).mkQ a := by
  exact (Classical.choose_spec (fiberCechDiagonalEquiv_exists E C R))
    (p.toFiber hP) a ha

/-- Naturality of the comparison on representatives. The hypothesis
on φ specifies its action on the coefficient germs themselves. The
proof transports the local potentials and hence also their differences. -/
theorem productCechPull_comparison (g : Y → S) (hg : Continuous g)
    (k : A →+ B) (hk : PullsBaseGerms P Q g k) (t : Y)
    (hP : BaseGermsLocal (g t) P) (hQ : BaseGermsLocal t Q)
    (E : GermCoordinates (g t) P R) (F : GermCoordinates t Q T)
    (φ : R →+* T)
    (hφ : ∀ (r : R) (f : S → A),
      (↑f : Germ (𝓝 (g t)) A) = E.write r →
      (↑(fun y => k (f (g y))) : Germ (𝓝 t) B) = F.write (φ r))
    (x : ProductCechHOne C (g t) P) :
    productCechComparison C hQ F (productCechPull g hg k hk t x) =
      diagonalCoeffMap C φ (productCechComparison C hP E x) := by
  refine Quot.inductionOn x ?_
  intro p
  obtain ⟨a,ha⟩ := (p.toFiber hP).exists_presentation E R
  change productCechComparison C hQ F (Quot.mk ProductOne.refines
      (ProductOne.pull (t := t) g hg k hk p)) =
    diagonalCoeffMap C φ (productCechComparison C hP E (Quot.mk ProductOne.refines p))
  rw [productCechComparison_mk hP E p a ha,diagonalCoeffMap_mkQ]
  apply productCechComparison_mk
  obtain ⟨u,hu,he⟩ := ha
  refine ⟨fun i x => φ (u i x),?_,?_⟩
  · intro i x hx
    refine (hu i x hx).mono ?_
    intro y hy
    change φ (a.val (x,y)) = φ (u i y) - φ (u i x)
    rw [hy,map_sub]
  · intro i j x hx
    change F.write (φ (u i x) - φ (u j x)) =
      (↑(fun y => k (p.val i j (g y,x))) : Germ (𝓝 t) B)
    rw [← map_sub]
    exact (hφ _ (fun s => p.val i j (s,x)) (he i j x hx).symm).symm

/-- The constant integral sheaf, expressed by its locally constant
representatives at each point. -/
def integerGerms (s : S) (q : Germ (𝓝 s) ℤ) : Prop :=
  ∃ n : ℤ, (↑(fun _ : S => n) : Germ (𝓝 s) ℤ) = q

theorem integerGerms_local (s : S) : BaseGermsLocal s integerGerms := by
  intro f h
  obtain ⟨n,hn⟩ := h
  have he : ∀ᶠ y in 𝓝 s, n = f y := Germ.coe_eq.mp hn
  obtain ⟨U,hU,ho,hs⟩ := mem_nhds_iff.mp he
  refine mem_of_superset (ho.mem_nhds hs) ?_
  intro t ht
  refine ⟨n,Germ.coe_eq.mpr ?_⟩
  exact mem_of_superset (ho.mem_nhds ht) hU

def integerCoordinates (s : S) : GermCoordinates s integerGerms ℤ where
  write n := ↑(fun _ : S => n)
  inj := by
    intro m n h
    have he : ∀ᶠ _y in 𝓝 s, m = n := Germ.coe_eq.mp h
    exact mem_of_mem_nhds he
  allowed n := ⟨n,rfl⟩
  onto := fun _ h => h
  add_rep := by
    intro m n f g hf hg
    have hm : ∀ᶠ y in 𝓝 s, f y = m := Germ.coe_eq.mp hf
    have hn : ∀ᶠ y in 𝓝 s, g y = n := Germ.coe_eq.mp hg
    apply Germ.coe_eq.mpr
    refine (hm.and hn).mono ?_
    intro y hy
    exact congrArg₂ (· + ·) hy.1 hy.2

theorem pullsIntegerGerms (g : Y → S) (hg : Continuous g) :
    PullsBaseGerms integerGerms integerGerms g (AddMonoidHom.id ℤ) := by
  intro t f h
  obtain ⟨n,hn⟩ := h
  have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
  have he : ∀ᶠ s in 𝓝 (g t), n = f s := Germ.coe_eq.mp hn
  exact ⟨n,Germ.coe_eq.mpr (ht.eventually he)⟩

/-- In integral coefficients the canonical pullback on the product
Čech colimit is the identity after restriction to the common fiber.
This proves bijectivity also for an empty fiber. -/
theorem integralCechPull_comparison (g : Y → S) (hg : Continuous g) (t : Y) :
    Function.Bijective (productCechPull (C := C) g hg (AddMonoidHom.id ℤ)
      (pullsIntegerGerms g hg) t) ∧
    ∀ x : ProductCechHOne C (g t) integerGerms,
      productCechComparison C (integerGerms_local t) (integerCoordinates t)
        (productCechPull g hg (AddMonoidHom.id ℤ) (pullsIntegerGerms g hg) t x) =
      productCechComparison C (integerGerms_local (g t)) (integerCoordinates (g t)) x := by
  let e := productCechComparison C (integerGerms_local (g t)) (integerCoordinates (g t))
  let d := productCechComparison C (integerGerms_local t) (integerCoordinates t)
  let f := productCechPull (C := C) g hg (AddMonoidHom.id ℤ) (pullsIntegerGerms g hg) t
  have hid : ∀ x : DiagonalHOne ℤ C ℤ, diagonalCoeffMap C (RingHom.id ℤ) x = x := by
    intro x
    obtain ⟨a,rfl⟩ := (diagonalBoundaries ℤ C ℤ).mkQ_surjective x
    rw [diagonalCoeffMap_mkQ]
    apply congrArg (diagonalBoundaries ℤ C ℤ).mkQ
    apply Subtype.ext
    funext p
    rfl
  have hrep : ∀ (r : ℤ) (a : S → ℤ),
      (↑a : Germ (𝓝 (g t)) ℤ) = (integerCoordinates (g t)).write r →
      (↑(fun y => (AddMonoidHom.id ℤ) (a (g y))) : Germ (𝓝 t) ℤ) =
        (integerCoordinates t).write ((RingHom.id ℤ) r) := by
    intro r a ha
    have ht : Tendsto g (𝓝 t) (𝓝 (g t)) := hg.continuousAt
    have he : ∀ᶠ s in 𝓝 (g t), a s = r := Germ.coe_eq.mp ha
    exact Germ.coe_eq.mpr (ht.eventually he)
  have heq : ∀ x, d (f x) = e x := by
    intro x
    exact (productCechPull_comparison g hg (AddMonoidHom.id ℤ)
      (pullsIntegerGerms g hg) t (integerGerms_local (g t))
      (integerGerms_local t) (integerCoordinates (g t)) (integerCoordinates t)
      (RingHom.id ℤ) hrep x).trans (hid (e x))
  refine ⟨⟨?_,?_⟩,heq⟩
  · intro x y h
    apply e.injective
    exact (heq x).symm.trans ((congrArg d h).trans (heq y))
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (d y)
    exact ⟨x,d.injective ((heq x).trans hx)⟩

end

end ComplexFiberBundle.Geometry.PeriodMaps