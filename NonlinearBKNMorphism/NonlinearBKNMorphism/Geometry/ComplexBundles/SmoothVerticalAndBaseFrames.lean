import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFrameAlgebra
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothProductCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open FrameAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.4, near line 434.
This is the local smooth frame step in the translation construction.
The relative holomorphic tangent is the project's P.T10. The conjugate
base tangent in CVec B is the graph b ↦ (b, I b). The sum index on h
orders the lifts of the conjugate of u before the lifts of u.
-/

universe u v w z

section Openness

variable {A : Type*} [TopologicalSpace A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jointAt (F : A → V →ₗ[ℝ] E) (x : A)
    (hc : ∀ v, ContinuousAt (fun y => F y v) x) (v : V) :
    ContinuousAt (fun p : A × V => F p.1 p.2) (x, v) := by
  let b := Module.finBasis ℝ V
  let g (i : Fin (Module.finrank ℝ V)) (p : A × V) :=
    b.repr p.2 i • F p.1 (b i)
  have hg (i : Fin (Module.finrank ℝ V)) : ContinuousAt (g i) (x, v) := by
    have h1 : Continuous (fun p : A × V => b.repr p.2 i) :=
      (b.coord i).continuous_of_finiteDimensional.comp continuous_snd
    have h2 : ContinuousAt (fun p : A × V => F p.1 (b i)) (x, v) :=
      Filter.Tendsto.comp (hc (b i))
        (show ContinuousAt (Prod.fst : A × V → A) (x, v) from continuous_fst.continuousAt)
    exact h1.continuousAt.smul h2
  have hs (s : Finset (Fin (Module.finrank ℝ V))) :
      ContinuousAt (fun p => ∑ i ∈ s, g i p) (x, v) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hg i).add ih
  have he : (fun p : A × V => F p.1 p.2) = (fun p => ∑ i, g i p) := by
    funext p
    have h := congrArg (F p.1) (b.sum_repr p.2)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [he]
  exact hs Finset.univ

/-- Independence at the center persists on an open neighborhood.
Compactness of the unit sphere gives a common neighborhood. -/
private theorem injectiveNear (F : A → V →ₗ[ℝ] E) (x : A)
    (hc : ∀ v, ContinuousAt (fun y => F y v) x)
    (hi : Function.Injective (F x)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (F y) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let K := Metric.sphere (0 : V) 1
  let N : Set (A × V) := {p | F p.1 p.2 ≠ 0}
  have hk : IsCompact K := isCompact_sphere (0 : V) 1
  have hn : ({x} : Set A) ×ˢ K ⊆ interior N := by
    rintro ⟨y, v⟩ hp
    have hy : y = x := hp.1
    subst y
    have hv : v ∈ Metric.sphere (0 : V) 1 := hp.2
    have hnorm : ‖v‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hv
    have hv0 : v ≠ 0 := by
      intro he
      rw [he, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hne : F x v ≠ 0 := fun h => hv0 (hi (h.trans (map_zero (F x)).symm))
    have ho : IsOpen {w : E | w ≠ 0} := isClosed_singleton.isOpen_compl
    exact mem_interior_iff_mem_nhds.mpr
      ((jointAt F x hc v).preimage_mem_nhds (ho.mem_nhds hne))
  obtain ⟨U, W, h1, h2, h3, h4, h5⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior hn
  have hu : IsOpen U := by assumption
  have hx : ({x} : Set A) ⊆ U := by assumption
  have hw : K ⊆ W := by assumption
  have huw : U ×ˢ W ⊆ interior N := by assumption
  have hxU : x ∈ U := hx (Set.mem_singleton x)
  filter_upwards [hu.mem_nhds hxU] with y hy
  intro v w he
  by_contra hne
  have hd : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hm : ‖v - w‖⁻¹ • (v - w) ∈ K := by
    change ‖v - w‖⁻¹ • (v - w) ∈ Metric.sphere (0 : V) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hz : F y (‖v - w‖⁻¹ • (v - w)) ≠ 0 :=
    interior_subset (huw (show (y, ‖v - w‖⁻¹ • (v - w)) ∈ U ×ˢ W from ⟨hy, hw hm⟩))
  exact hz (by rw [map_smul, map_sub, he, sub_self, smul_zero])

private theorem bijectiveOfModel {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : V →ₗ[ℝ] W) (ht : Function.Bijective T)
    (L : V →ₗ[ℝ] W) (hl : Function.Injective L) : Function.Bijective L := by
  let e := LinearEquiv.ofBijective T ht
  let f := e.symm.toLinearMap.comp L
  have hs : Function.Surjective f := by
    rw [← LinearMap.injective_iff_surjective]
    exact e.symm.injective.comp hl
  refine ⟨hl, ?_⟩
  intro w
  obtain ⟨v, hv⟩ := hs (e.symm w)
  exact ⟨v, e.symm.injective hv⟩

end Openness

/-- Smoothness of a complexified base tangent field along the map f,
tested in a base tangent chart containing the image point. -/
def SmoothBaseAt (B V : Type u)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type v} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type w} [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) (a : X → CVec B) (x : X) : Prop :=
  ∃ s : S, f x ∈ (chartAt B s).source ∧
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞
      (fun y => inChartD ℂ (chartAt B s) (f y) (vr (a y))) x ∧
    ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞
      (fun y => inChartD ℂ (chartAt B s) (f y) (vi (a y))) x

private def baseI (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] : B →ₗ[ℝ] B :=
  (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ

private theorem baseSquare (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :
    ∀ v : B, baseI B (baseI B v) = -v := by
  intro v
  change Complex.I • Complex.I • v = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

private theorem tangentGraph (P : ComplexFiberBundleOver B V X S Y) (y : X) :
    (P.T10 y : Set (ComplexTangent B V y)) =
      Set.range (pairIn (verticalSpace B V P.f y).subtype (-(P.J y))) := by
  apply Set.ext
  intro z
  change z ∈ P.T10 y ↔ ∃ a : verticalSpace B V P.f y,
    vec a.val (-(P.J y a).val) = z
  constructor
  · rintro ⟨a, ha⟩
    first
    | exact ⟨a, ha⟩
    | exact ⟨a, Eq.symm ha⟩
    | refine ⟨a, ?_⟩
      apply vec_ext
      · first | exact ha.1 | exact ha.1.symm
      · first | exact ha.2 | exact ha.2.symm
    | refine ⟨⟨vr z, a⟩, ?_⟩
      apply vec_ext
      · rfl
      · first | exact ha | exact ha.symm
    | obtain ⟨hv, he⟩ := ha
      refine ⟨⟨a, hv⟩, ?_⟩
      first | exact he | exact he.symm
  · rintro ⟨a, rfl⟩
    first
    | exact ⟨a, rfl⟩
    | exact ⟨a, rfl, rfl⟩
    | exact ⟨a.property, rfl⟩
    | exact ⟨a.val, a.property, rfl⟩

namespace ProductPatch

variable {P : ComplexFiberBundleOver B V X S Y} (p : ProductPatch P)

/-- Transport the center complex structure to the real fiber model.
The map T_y - J_y T_y J₀ is twice the complex-linear projection of T_y.
It equals twice T_x at the center. Shrinking preserves invertibility. -/
theorem verticalFamily {x : X} (hx : x ∈ p.c.source) :
    ∃ (U : Set X) (m : ℕ) (a : Fin m → (y : X) → verticalSpace B V P.f y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ p.c.source ∧
      ∀ y ∈ U, (∀ i, SmoothTangentAt B V (fun z => (a i z).val) y) ∧
        Function.Bijective (coordinates (P.J y) (fun i => a i y)) := by
  let e := LinearEquiv.ofBijective (p.vertLift x) (p.vertLift_bijective hx)
  let J : V →ₗ[ℝ] V := e.symm.toLinearMap.comp ((P.J x).comp (p.vertLift x))
  have ec (v : V) : P.J x (p.vertLift x v) = p.vertLift x (J v) :=
    (e.apply_symm_apply (P.J x (p.vertLift x v))).symm
  have sq (v : V) : J (J v) = -v := by
    apply (p.vertLift_bijective hx).1
    rw [← ec (J v), ← ec v, P.square, map_neg]
  let A (y : X) : V →ₗ[ℝ] verticalSpace B V P.f y :=
    p.vertLift y - (P.J y).comp ((p.vertLift y).comp J)
  have ea (y : X) (v : V) : A y v =
      p.vertLift y v - P.J y (p.vertLift y (J v)) := rfl
  have intertwine (y : X) (v : V) : P.J y (A y v) = A y (J v) := by
    rw [ea y v, ea y (J v), map_sub, P.square, sq, map_neg, map_neg,
      sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have center (v : V) : A x v = p.vertLift x v + p.vertLift x v := by
    rw [ea x v, ← ec v, P.square, sub_neg_eq_add]
  have smooth (v : V) (y : X) (hy : y ∈ p.c.source) :
      SmoothTangentAt B V (fun z => (A z v).val) y := by
    have hv := p.smoothVert hy v
    have hw := P.smooth_J (fun z => p.vertLift z (J v)) y (p.smoothVert hy (J v))
    unfold SmoothTangentAt at hv hw ⊢
    change ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞
      (fun z => chartD B V y z
        ((p.vertLift z v).val - (P.J z (p.vertLift z (J v))).val)) y
    simp only [map_sub]
    exact hv.sub hw
  let G (y : X) : V →ₗ[ℝ] (B × V) :=
    (chartD B V x y).comp ((verticalSpace B V P.f y).subtype.comp (A y))
  have hc (v : V) : ContinuousAt (fun y => G y v) x := by
    have h := smooth v x hx
    unfold SmoothTangentAt at h
    exact h.continuousAt
  have hi : Function.Injective (G x) := by
    intro v w h
    have he : (A x v).val = (A x w).val :=
      (chartD_injective (B := B) (V := V) x) h
    have he' : A x v = A x w := Subtype.ext he
    rw [center v, center w] at he'
    exact (p.vertLift_bijective hx).1 (cancelDouble he')
  have hn : p.c.source ∩ {y | Function.Injective (G y)} ∈ 𝓝 x :=
    inter_mem (p.c.open_source.mem_nhds hx) (injectiveNear G x hc hi)
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hn
  obtain ⟨m, b, hb⟩ := existsCoordinates J sq
  refine ⟨U, m, fun i y => A y (b i), ho, hxU, fun _ hy => (hU hy).1, ?_⟩
  intro y hy
  have hsrc := (hU hy).1
  have hgy : Function.Injective (G y) := (hU hy).2
  have ha : Function.Injective (A y) := by
    intro v w h
    apply hgy
    change chartD B V x y (A y v).val = chartD B V x y (A y w).val
    rw [h]
  have hbij := bijectiveOfModel (p.vertLift y) (p.vertLift_bijective hsrc) (A y) ha
  exact ⟨fun i => smooth (b i) y hsrc,
    coordinatesMap J (P.J y) (A y) hbij (intertwine y) b hb⟩

theorem smoothPulledBase {y : X} (hy : y ∈ p.c.source) (b : B) :
    SmoothBaseAt B V P.f (fun z => vec (p.baseD z b) (Complex.I • p.baseD z b)) y := by
  refine ⟨p.s, p.lies y hy, ?_, ?_⟩
  · have h : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞ (fun _ : X => b) y :=
      contMDiffAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [p.c.open_source.mem_nhds hy] with z hz
    exact (p.baseInfo hz).2 b
  · have h : ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) ∞
        (fun _ : X => Complex.I • b) y := contMDiffAt_const
    apply h.congr_of_eventuallyEq
    filter_upwards [p.c.open_source.mem_nhds hy] with z hz
    change inChartD ℂ (chartAt B p.s) (P.f z) (Complex.I • p.baseD z b) =
      Complex.I • b
    rw [map_smul, (p.baseInfo hz).2 b]

end ProductPatch

/-- Smooth local frames k and u of the relative holomorphic tangent and
of the pulled-back conjugate tangent, with a simultaneous smooth lift h.
The two real components of the displayed projected vectors are the
complexification of the actual bundle differential. The last bijection
states independence and spanning for the ordered frame (conjugate k,k,h). -/
theorem existsSmoothVerticalAndBaseFrames (P : ComplexFiberBundleOver B V X S Y)
    (x : X) :
    ∃ (U : Set X) (m n : ℕ)
      (k : Fin m → (y : X) → ComplexTangent B V y)
      (u : Fin n → X → CVec B)
      (h : Fin n ⊕ Fin n → (y : X) → ComplexTangent B V y),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
        (∀ i, SmoothComplexAt B V (k i) y) ∧
        IsComplexFrame (P.T10 y : Set (ComplexTangent B V y)) (fun i => k i y) ∧
        (∀ j, SmoothBaseAt B V P.f (u j) y) ∧
        IsComplexFrame (Set.range (fun b : B => vec b (Complex.I • b))) (fun j => u j y) ∧
        (∀ j, SmoothComplexAt B V (h j) y) ∧
        (∀ j,
          vec (bundleD (B := B) (V := V) P.f y (vr (h (Sum.inl j) y)))
              (bundleD (B := B) (V := V) P.f y (vi (h (Sum.inl j) y))) =
            conjugateVec (u j y) ∧
          vec (bundleD (B := B) (V := V) P.f y (vr (h (Sum.inr j) y)))
              (bundleD (B := B) (V := V) P.f y (vi (h (Sum.inr j) y))) = u j y) ∧
        (∀ i, SmoothComplexAt B V (fun z => conjugateVec (k i z)) y) ∧
        Function.Bijective (fullMap (fun i => k i y) (fun j => h j y)) := by
  obtain ⟨p, hx⟩ := ProductPatch.existsAt P x
  obtain ⟨U, m, a, ho, hxU, hsub, ha⟩ := p.verticalFamily hx
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨n, b, hb⟩ := existsCoordinates (baseI B) (baseSquare B)
  let k : Fin m → (y : X) → ComplexTangent B V y := fun i y =>
    pairIn (verticalSpace B V P.f y).subtype (-(P.J y)) (a i y)
  let u : Fin n → X → CVec B := fun j y =>
    vec (p.baseD y (b j)) (Complex.I • p.baseD y (b j))
  let h : Fin n ⊕ Fin n → (y : X) → ComplexTangent B V y := fun j y =>
    Sum.elim (fun i => pairIn (p.horizontal y) (-(baseI B)) (b i))
      (fun i => pairIn (p.horizontal y) (baseI B) (b i)) j
  refine ⟨U, m, n, k, u, h, ho, hxU, ?_⟩
  intro y hy
  have hs := hsub hy
  obtain ⟨has, hab⟩ := ha y hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨has i, ?_⟩
    have hj := P.smooth_J (a i) y (has i)
    change SmoothTangentAt B V (fun z => -((P.J z (a i z)).val)) y
    unfold SmoothTangentAt at hj ⊢
    simp only [map_neg]
    exact hj.neg
  · rw [tangentGraph P y]
    have hl : Function.Injective (verticalSpace B V P.f y).subtype := by
      intro v w h0
      exact Subtype.ext h0
    exact pairedFrame (verticalSpace B V P.f y).subtype hl (-(P.J y))
      (negSquare (P.J y) (P.square y)) (fun i => a i y)
      (coordinatesNeg (P.J y) (fun i => a i y) hab)
  · intro j
    exact p.smoothPulledBase hs (b j)
  · let T := (p.baseD y).restrictScalars ℝ
    have ht : Function.Bijective T := (p.baseInfo hs).1
    have hi (v : B) : baseI B (T v) = T (baseI B v) :=
      (map_smul (p.baseD y) Complex.I v).symm
    have hbt := coordinatesMap (baseI B) (baseI B) T ht hi b hb
    have hid : Function.Injective (LinearMap.id : B →ₗ[ℝ] B) := by
      intro v w h0
      exact h0
    exact pairedFrame (LinearMap.id : B →ₗ[ℝ] B) hid (baseI B) (baseSquare B)
      (fun j => p.baseD y (b j)) hbt
  · rintro (j | j)
    · exact ⟨p.smoothInvD hs (b j, 0), p.smoothInvD hs (-(Complex.I • b j), 0)⟩
    · exact ⟨p.smoothInvD hs (b j, 0), p.smoothInvD hs (Complex.I • b j, 0)⟩
  · intro j
    let D := bundleD (B := B) (V := V) P.f y
    have hd (v : B) : D (p.horizontal y v) = p.baseD y v := p.projection hs (v, 0)
    constructor
    · change vec (D (p.horizontal y (b j))) (D (p.horizontal y (-(Complex.I • b j)))) =
        vec (p.baseD y (b j)) (-(Complex.I • p.baseD y (b j)))
      rw [hd, hd, map_neg, map_smul]
    · change vec (D (p.horizontal y (b j))) (D (p.horizontal y (Complex.I • b j))) =
        vec (p.baseD y (b j)) (Complex.I • p.baseD y (b j))
      rw [hd, hd, map_smul]
  · intro i
    refine ⟨has i, ?_⟩
    change SmoothTangentAt B V (fun z => -(-((P.J z (a i z)).val))) y
    simp only [neg_neg]
    exact P.smooth_J (a i) y (has i)
  · exact fullFrame (verticalSpace B V P.f y).subtype (p.horizontal y)
      (P.J y) (baseI B) (P.square y) (baseSquare B)
      (fun i => a i y) b hab hb (p.splitting hs)

end ComplexFiberBundle.Geometry.ComplexBundles

end
