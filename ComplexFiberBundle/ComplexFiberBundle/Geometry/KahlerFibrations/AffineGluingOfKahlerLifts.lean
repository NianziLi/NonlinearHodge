import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerConnectionTorsor
import ComplexFiberBundle.Geometry.DolbeaultOperators.SmoothGluingOfInducingLifts
import Mathlib.Tactic.Choose

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff BigOperators
open NonlinearHodge.PaperGeometry
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.AffineRH218
open NzLean.RelativelyKahlerFibrations.KahlerAffine49
open NzLean.ComplexGeometry.AdaptedLifts (cut_sum support_inside finite_near smooth_weighted)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.KahlerFibrations

universe v w uX uS uY

/- Li–Sheng, arXiv:2602.13838v3, §4, proof of Proposition 4.10,
   line 1570. We perform the affine calculation of Lemma 4.9 in its
   defining coordinate equations. This allows the origin to be chosen
   separately on each cover member, before a global origin exists. -/

variable {ι : Type w}

private lemma weight_cut {S : Type uS} [TopologicalSpace S]
    (ρ : PartitionOfUnity ι S Set.univ) (s : S) :
    ∃ I : Finset ι, (∀ i, ρ i s ≠ 0 → i ∈ I) ∧
      (∑ i ∈ I, ρ i s) = 1 := by
  obtain ⟨I,hI⟩ := finite_near ρ s
  have h : ∀ i, ρ i s ≠ 0 → i ∈ I := hI.self_of_nhds
  refine ⟨I,h,?_⟩
  rw [← cut_sum (fun i => ρ i s) I h (fun i => ρ i s) (fun _ hi => hi)]
  first
  | apply ρ.sum_eq_one <;> exact Set.mem_univ _
  | apply ρ.finsum_eq_one <;> exact Set.mem_univ _
  | apply ρ.sum_eq_one' <;> exact Set.mem_univ _

/-- A normalized real combination preserves a common value under a
complex-linear map. Only indices of nonzero weight need that value. -/
private lemma linear_average {E W : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup W] [Module ℂ W] (L : E →ₗ[ℂ] W)
    (I : Finset ι) (r : ι → ℝ) (hr : (∑ i ∈ I, r i) = 1)
    (t : ι → E) (a : W) (ht : ∀ i, r i ≠ 0 → L (t i) = a) :
    L (∑ i ∈ I, (r i : ℂ) • t i) = a := by
  rw [map_sum]
  calc
    _ = ∑ i ∈ I, (r i : ℂ) • a := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
      by_cases hi : r i = 0
      · simp only [hi, Complex.ofReal_zero, zero_smul]
      · rw [ht i hi]
    _ = a := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hr,
        Complex.ofReal_one, one_smul]

private lemma bar_weighted {E : Type v} [AddCommGroup E] [Module ℝ E]
    (I : Finset ι) (r : ι → ℝ) (t : ι → CVec E) :
    barV (∑ i ∈ I, (r i : ℂ) • t i) =
      ∑ i ∈ I, (r i : ℂ) • barV (t i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, sub_self] using
      (barV_sub (0 : CVec E) 0)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, barV_add,
      barV_smul, Complex.conj_ofReal, ih]

section Coefficients

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [SMulCommClass ℝ ℂ V]

private lemma read_real {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (r : ℝ) (z : CVec E) :
    readCoord L ((r : ℂ) • z) = r • readCoord L z := by
  have swap (a : ℂ) (w : V) : a • (r • w) = r • (a • w) :=
    (smul_comm r a w).symm
  simp only [readCoord, vr_smul, vi_smul, Complex.ofReal_re,
    Complex.ofReal_im, zero_smul, sub_zero, add_zero, map_smul,
    swap, ← smul_add]

private lemma read_weighted {E : Type v} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] V) (I : Finset ι) (r : ι → ℝ)
    (t : ι → CVec E) (a : ι → V)
    (ht : ∀ i, r i ≠ 0 → readCoord L (t i) = a i) :
    readCoord L (∑ i ∈ I, (r i : ℂ) • t i) =
      ∑ i ∈ I, r i • a i := by
  classical
  have hadd (z w : CVec E) :
      readCoord L (z + w) = readCoord L z + readCoord L w := by
    simp only [readCoord, vr_add, vi_add, map_add, smul_add]
    abel
  induction I using Finset.induction_on with
  | empty =>
    have he := hadd 0 0
    rw [zero_add] at he
    have hz : readCoord L 0 = 0 :=
      add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa only [Finset.sum_empty] using hz
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih, read_real]
    by_cases h : r i = 0
    · simp only [h, zero_smul]
    · rw [ht i h]

end Coefficients

section AffineCalculation

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [SMulCommClass ℝ ℂ V]

private lemma combine_zero {a b c d e f : ℝ}
    (h : a + c + e = 0) (k : b + d + f = 0) :
    a + b + (c + d) + (e + f) = 0 := by
  calc
    _ = (a + c + e) + (b + d + f) := by abel
    _ = 0 := by rw [h, k, zero_add]

variable {g : B × V → MetricTensor V} {p : B × V}
  {b d : B} {F H : V → V}

/-- The metric preservation equation is additive in the pair consisting
of base velocity and vertical coefficient. -/
private lemma omega_add (hF : OmegaAndJAt g p b F)
    (hH : OmegaAndJAt g p d H) :
    OmegaAndJAt g p (b + d) (fun z => F z + H z) := by
  refine ⟨hF.1.add hH.1, ?_⟩
  intro u v
  have hf : DifferentiableAt ℝ F p.2 := hF.1.restrictScalars ℝ
  have hh : DifferentiableAt ℝ H p.2 := hH.1.restrictScalars ℝ
  have hder : fderiv ℝ (fun z => F z + H z) p.2 =
      fderiv ℝ F p.2 + fderiv ℝ H p.2 :=
    (hf.hasFDerivAt.add hh.hasFDerivAt).fderiv
  have hp : (b + d,F p.2 + H p.2) = (b,F p.2) + (d,H p.2) := rfl
  rw [hder, hp]
  simp only [map_add, ContinuousLinearMap.add_apply, smul_add]
  exact combine_zero (hF.2 u v) (hH.2 u v)

/-- The scalar is constant along the coordinate fiber. Thus no derivative
of the partition weight occurs in the vertical preservation equation. -/
private lemma omega_scale (r : ℝ) (hF : OmegaAndJAt g p b F) :
    OmegaAndJAt g p (r • b) (fun z => r • F z) := by
  constructor
  · have he : DifferentiableAt ℂ
        (fun z => algebraMap ℝ ℂ r • F z) p.2 :=
      hF.1.const_smul (algebraMap ℝ ℂ r)
    simpa only [IsScalarTower.algebraMap_smul] using he
  · intro u v
    have hf : DifferentiableAt ℝ F p.2 := hF.1.restrictScalars ℝ
    have hder : fderiv ℝ (fun z => r • F z) p.2 =
        r • fderiv ℝ F p.2 :=
      (hf.hasFDerivAt.const_smul r).fderiv
    have hp : (r • b,r • F p.2) = r • (b,F p.2) := rfl
    have hc (w : V) : Complex.I • (r • w) = r • (Complex.I • w) :=
      (smul_comm r Complex.I w).symm
    rw [hder, hp]
    simp only [map_smul, ContinuousLinearMap.smul_apply, hc,
      ← smul_add, hF.2 u v, smul_zero]

/-- Subtract a local origin, sum the homogeneous equations of the
weighted differences, and translate back by the origin. -/
private lemma omega_average (hH : OmegaAndJAt g p b H)
    (I : Finset ι) (r : ι → ℝ) (hr : (∑ i ∈ I, r i) = 1)
    (P : ι → V → V)
    (hP : ∀ i, r i ≠ 0 → OmegaAndJAt g p b (P i)) :
    OmegaAndJAt g p b (fun z => ∑ i ∈ I, r i • P i z) := by
  classical
  have hz : OmegaAndJAt g p 0 (fun _ : V => 0) := by
    simpa only [zero_smul] using omega_scale (0 : ℝ) hH
  have hd (i : ι) :
      OmegaAndJAt g p 0 (fun z => r i • (P i z - H z)) := by
    by_cases hi : r i = 0
    · simpa only [hi, zero_smul] using hz
    · have hdiff : OmegaAndJAt g p 0 (fun z => P i z - H z) := by
        simpa only [neg_one_smul, add_neg_cancel, sub_eq_add_neg] using
          omega_add (hP i hi) (omega_scale (-1 : ℝ) hH)
      simpa only [smul_zero] using omega_scale (r i) hdiff
  have hs (J : Finset ι) :
      OmegaAndJAt g p 0 (fun z => ∑ i ∈ J, r i • (P i z - H z)) := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | @insert i J hi ih =>
      simpa only [Finset.sum_insert hi, zero_add] using omega_add (hd i) ih
  simpa only [zero_add, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hr, one_smul, sub_add_cancel] using
    omega_add (hs I) hH

end AffineCalculation

section Bundle

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type uX} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type uS} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type uY} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
    (B := B) (V := V) (Y := Y) f)
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The part of an adapted coefficient chart lying above the base patch. -/
def liftCoefficientDomain (c : Coord G) (U : Set S) : Set ((B × V) × B) :=
  (c.total.target ×ˢ Set.univ) ∩
    ((fun w : (B × V) × B => c.base.symm w.1.1) ⁻¹' U)

/-- The equations of `IsKahlerConnection` restricted to the inverse image
of U. A representative has arbitrary values outside that inverse image.
The conjugate quotient specifies the common Dolbeault component. -/
def IsKahlerConnectionOn (M : FiberKahlerMetric G) (d : DbarField G)
    (U : Set S) (P : Lift10 G) : Prop :=
  (∀ x : X, f x ∈ U → ∀ b : B, cMap (proj G x) (P x b) = incl10 b) ∧
  (∀ x : X, f x ∈ U → ∀ b : B,
    (vertical01 G x).mkQ (barV (P x b)) = d x b) ∧
  ∀ c : Coord G, ∃ A C : (B × V) × B → V,
    ContDiffOn ℝ ∞ A (liftCoefficientDomain G c U) ∧
    ContDiffOn ℝ ∞ C (liftCoefficientDomain G c U) ∧
    (∀ x ∈ c.total.source, f x ∈ U → ∀ b : B,
      readCoord (fiberD c.total x) (P x b) =
        A (c.total x,baseD c.base (f x) b) ∧
      readCoord (fiberD c.total x) (barV (P x b)) =
        C (c.total x,baseD c.base (f x) b)) ∧
    ∀ x ∈ c.total.source, f x ∈ U → ∀ u : B,
      OmegaAndJAt (metricIn G M c) (c.total x) u
        (fun z => A (((c.total x).1,z),u) + C (((c.total x).1,z),u))

lemma isKahlerConnectionOn_univ (M : FiberKahlerMetric G) (d : DbarField G)
    (P : Lift10 G) :
    IsKahlerConnectionOn G M d Set.univ P ↔ IsKahlerConnection G M d P := by
  simp [IsKahlerConnectionOn, liftCoefficientDomain, IsKahlerConnection]

/-- Pointwise locally finite sum of the real-weighted complex-linear lifts. -/
def weightedKahlerLift (ρ : PartitionOfUnity ι S Set.univ)
    (P : ι → Lift10 G) : Lift10 G :=
  fun x => ∑ᶠ i, (ρ i (f x) : ℂ) • P i x

lemma weightedKahlerTerm_off {U : ι → Set S}
    (ρ : PartitionOfUnity ι S Set.univ) (hsub : ρ.IsSubordinate U)
    (P : ι → Lift10 G) (i : ι) (x : X) (hx : f x ∉ U i) :
    (ρ i (f x) : ℂ) • P i x = 0 := by
  have hz : ρ i (f x) = 0 := by
    by_contra hn
    exact hx (support_inside ρ hsub i (f x) hn)
  simp only [hz, Complex.ofReal_zero, zero_smul]

private lemma weightedKahlerLift_apply (ρ : PartitionOfUnity ι S Set.univ)
    (P : ι → Lift10 G) (x : X) (b : B) (I : Finset ι)
    (hI : ∀ i, ρ i (f x) ≠ 0 → i ∈ I) :
    weightedKahlerLift G ρ P x b = ∑ i ∈ I, (ρ i (f x) : ℂ) • P i x b := by
  have he : weightedKahlerLift G ρ P x =
      ∑ i ∈ I, (ρ i (f x) : ℂ) • P i x :=
    cut_sum (fun i => ρ i (f x)) I hI
      (fun i => (ρ i (f x) : ℂ) • P i x)
      (fun i hi => by simp only [hi, Complex.ofReal_zero, zero_smul])
  rw [he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]

private def blendCoefficient (ρ : PartitionOfUnity ι S Set.univ)
    (c : Coord G) (A : ι → (B × V) × B → V) (w : (B × V) × B) : V :=
  ∑ᶠ i, ρ i (c.base.symm w.1.1) • A i w

/-- A single finite sum represents the coefficient on an entire vertical
slice, since the base coordinate stays fixed. -/
private lemma blendCoefficient_at (ρ : PartitionOfUnity ι S Set.univ)
    (c : Coord G) (A : ι → (B × V) × B → V)
    (x : X) (hx : x ∈ c.total.source) (I : Finset ι)
    (hI : ∀ i, ρ i (f x) ≠ 0 → i ∈ I) (z : V) (u : B) :
    blendCoefficient G ρ c A (((c.total x).1,z),u) =
      ∑ i ∈ I, ρ i (f x) • A i (((c.total x).1,z),u) := by
  have hb : c.base.symm (c.total x).1 = f x := by
    rw [c.projection x hx, c.base.left_inv (c.lies_over x hx)]
  change (∑ᶠ i, ρ i (c.base.symm (c.total x).1) •
    A i (((c.total x).1,z),u)) = _
  rw [hb]
  exact cut_sum (fun i => ρ i (f x)) I hI
    (fun i => ρ i (f x) • A i (((c.total x).1,z),u))
    (fun i hi => by simp only [hi, zero_smul])

/-- Smooth zero extension and local finiteness, applied in an adapted
chart to either coefficient block of the lift. -/
private lemma blendCoefficient_smooth {U : ι → Set S}
    (hU : ∀ i, IsOpen (U i)) (ρ : PartitionOfUnity ι S Set.univ)
    (hsub : ρ.IsSubordinate U) (c : Coord G)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (fun s : B => ρ i (c.base.symm s)) c.base.target)
    (A : ι → (B × V) × B → V)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (liftCoefficientDomain G c (U i))) :
    ContDiffOn ℝ ∞ (blendCoefficient G ρ c A) (c.total.target ×ˢ Set.univ) := by
  intro y hy
  have ht : y.1 ∈ c.total.target := hy.1
  have hx := c.total.map_target ht
  have hb : y.1.1 ∈ c.base.target := by
    rw [← c.total.right_inv ht, c.projection _ hx]
    exact c.base.map_source (c.lies_over _ hx)
  let k : (B × V) × B → S := fun w => c.base.symm w.1.1
  have hid : ContDiffAt ℝ ∞ (fun w : (B × V) × B => w) y := contDiffAt_id
  let pr : (B × V) × B → B := fun w => w.1.1
  have hπ : ContDiffAt ℝ ∞ pr y := hid.fst.fst
  have hinv : ContinuousAt (fun s : B => c.base.symm s) (pr y) :=
    c.base.symm.continuousAt hb
  have hk : ContinuousAt k y := by
    change ContinuousAt ((fun s : B => c.base.symm s) ∘ pr) y
    exact hinv.comp hπ.continuousAt
  apply ContDiffAt.contDiffWithinAt
  refine smooth_weighted ρ hsub k y hk A ?_ ?_
  · intro i
    have hw : ContDiffAt ℝ ∞ (fun s : B => ρ i (c.base.symm s)) (pr y) :=
      (hρ i).contDiffAt (c.base.open_target.mem_nhds hb)
    change ContDiffAt ℝ ∞ ((fun s : B => ρ i (c.base.symm s)) ∘ pr) y
    exact hw.comp y hπ
  · intro i hi
    have h₁ : (c.total.target ×ˢ (Set.univ : Set B)) ∈ 𝓝 y :=
      (c.total.open_target.prod isOpen_univ).mem_nhds hy
    have h₂ : k ⁻¹' (U i) ∈ 𝓝 y := hk ((hU i).mem_nhds hi)
    exact (hA i).contDiffAt (inter_mem h₁ h₂)

/-- Gluing step in Proposition 4.10. Smoothness of the partition is
expressed in the adapted base charts. The weights are pulled back by f.
The first conclusion is the global smooth splitting, and the second
includes its prescribed Dolbeault quotient and Kähler preservation. -/
lemma glueLocalKahlerConnections (M : FiberKahlerMetric G) (d : DbarField G)
    (_hd : IsDbar G d) (_hlift : LiftingCondition G d)
    (U : ι → Set S) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ s : S, ∃ i, s ∈ U i)
    (P : ι → Lift10 G)
    (hP : ∀ i, IsKahlerConnectionOn G M d (U i) (P i))
    (ρ : PartitionOfUnity ι S Set.univ) (hsub : ρ.IsSubordinate U)
    (hρ : ∀ (i : ι) (c : Coord G),
      ContDiffOn ℝ ∞ (fun s : B => ρ i (c.base.symm s)) c.base.target) :
    IsLift10 G (weightedKahlerLift G ρ P) ∧
      IsKahlerConnection G M d (weightedKahlerLift G ρ P) := by
  classical
  have h : IsKahlerConnection G M d (weightedKahlerLift G ρ P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x b
      obtain ⟨I,hI,h1⟩ := weight_cut ρ (f x)
      rw [weightedKahlerLift_apply G ρ P x b I hI]
      exact linear_average (cMap (proj G x)) I (fun i => ρ i (f x)) h1
        (fun i => P i x b) (incl10 b) (fun i hi =>
          (hP i).1 x (support_inside ρ hsub i (f x) hi) b)
    · intro x b
      obtain ⟨I,hI,h1⟩ := weight_cut ρ (f x)
      rw [weightedKahlerLift_apply G ρ P x b I hI,
        bar_weighted I (fun i => ρ i (f x)) (fun i => P i x b)]
      exact linear_average (vertical01 G x).mkQ I (fun i => ρ i (f x)) h1
        (fun i => barV (P i x b)) (d x b) (fun i hi =>
          (hP i).2.1 x (support_inside ρ hsub i (f x) hi) b)
    · intro c
      choose A C e using (fun i : ι => (hP i).2.2 c)
      refine ⟨blendCoefficient G ρ c A, blendCoefficient G ρ c C,
        ?_, ?_, ?_, ?_⟩
      · exact blendCoefficient_smooth G hU ρ hsub c (fun i => hρ i c) A
          (fun i => (e i).1)
      · exact blendCoefficient_smooth G hU ρ hsub c (fun i => hρ i c) C
          (fun i => (e i).2.1)
      · intro x hx b
        obtain ⟨I,hI,_⟩ := weight_cut ρ (f x)
        have here (D : ι → (B × V) × B → V) (u : B) :
            blendCoefficient G ρ c D (c.total x,u) =
              ∑ i ∈ I, ρ i (f x) • D i (c.total x,u) :=
          blendCoefficient_at G ρ c D x hx I hI (c.total x).2 u
        rw [weightedKahlerLift_apply G ρ P x b I hI,
          bar_weighted I (fun i => ρ i (f x)) (fun i => P i x b),
          here A, here C]
        constructor
        · exact read_weighted (fiberD c.total x) I (fun i => ρ i (f x))
            (fun i => P i x b) (fun i => A i (c.total x,baseD c.base (f x) b))
            (fun i hi => ((e i).2.2.1 x hx
              (support_inside ρ hsub i (f x) hi) b).1)
        · exact read_weighted (fiberD c.total x) I (fun i => ρ i (f x))
            (fun i => barV (P i x b))
            (fun i => C i (c.total x,baseD c.base (f x) b))
            (fun i hi => ((e i).2.2.1 x hx
              (support_inside ρ hsub i (f x) hi) b).2)
      · intro x hx u
        obtain ⟨j,hj⟩ := hcover (f x)
        obtain ⟨I,hI,h1⟩ := weight_cut ρ (f x)
        let F (i : ι) (z : V) : V :=
          A i (((c.total x).1,z),u) + C i (((c.total x).1,z),u)
        have hF (i : ι) (hi : f x ∈ U i) :
            OmegaAndJAt (metricIn G M c) (c.total x) u (F i) :=
          (e i).2.2.2 x hx hi u
        have hslice :
            (fun z : V => blendCoefficient G ρ c A (((c.total x).1,z),u) +
              blendCoefficient G ρ c C (((c.total x).1,z),u)) =
            (fun z : V => ∑ i ∈ I, ρ i (f x) • F i z) := by
          funext z
          rw [blendCoefficient_at G ρ c A x hx I hI z u,
            blendCoefficient_at G ρ c C x hx I hI z u]
          simp only [F, smul_add, Finset.sum_add_distrib]
        rw [hslice]
        exact omega_average (hF j hj) I (fun i => ρ i (f x)) h1 F
          (fun i hi => hF i (support_inside ρ hsub i (f x) hi))
  refine ⟨⟨h.1, ?_, ?_⟩, h⟩
  · intro c
    obtain ⟨A,C,hA,_,he,_⟩ := h.2.2 c
    exact ⟨A,hA,fun x hx b => (he x hx b).1⟩
  · intro c
    obtain ⟨A,C,_,hC,he,_⟩ := h.2.2 c
    exact ⟨C,hC,fun x hx b => (he x hx b).2⟩

end Bundle

end ComplexFiberBundle.Geometry.KahlerFibrations

end
