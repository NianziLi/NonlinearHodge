import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Homotopy.Lifting

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Associated bundles,
Definition 2.34, source line 1051. This module proves the covering and
product step in the auxiliary compact-real-form argument.

We use the local regular level-set definition of an embedded real Lie
subgroup. Its Lie algebra is represented inside the ambient tangent space
at the identity by velocities of curves locally in the subgroup.
-/

noncomputable section

open Set Filter Topology unitInterval
open scoped Manifold ContDiff

namespace NzLean.Algebra.CoveringRetractionAndTorusProduct

/-- A continuous homotopy starting at the identity, ending in the specified
set, and fixing that set at every time. -/
def IsStrongDeformation {X : Type*} [TopologicalSpace X]
    (A : Set X) (F : C(X × I, X)) : Prop :=
  (∀ x, F (x, 0) = x) ∧
  (∀ x, F (x, 1) ∈ A) ∧
  ∀ x ∈ A, ∀ t : I, F (x, t) = x

/-- The initial condition and projection equation for the lifted homotopy. -/
def LiftsFromIdentity {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] (p : X → Y)
    (F : C(Y × I, Y)) (L : C(X × I, X)) : Prop :=
  (∀ x, L (x, 0) = x) ∧
  ∀ (x : X) (t : I), p (L (x, t)) = F (p x, t)

private lemma continuousSlice {X : Type*} [TopologicalSpace X]
    (L : C(X × I, X)) (x : X) : Continuous (fun t : I => L (x, t)) :=
  L.continuous.comp (continuous_const.prodMk continuous_id)

private lemma liftDeformation {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] {p : X → Y}
    (hp : IsCoveringMap p) (hc : Continuous p)
    {A : Set Y} {F : C(Y × I, Y)} (hF : IsStrongDeformation A F) :
    ∃ L : C(X × I, X), LiftsFromIdentity p F L ∧
      IsStrongDeformation (p ⁻¹' A) L ∧
      ∀ M : C(X × I, X), LiftsFromIdentity p F M → M = L := by
  -- The covering homotopy lifting theorem takes time as the first coordinate.
  let B : C(I × X, Y) :=
    ⟨fun a => F (p a.2, a.1),
      F.continuous.comp ((hc.comp continuous_snd).prodMk continuous_fst)⟩
  have hB : ∀ x, B (0, x) = p ((ContinuousMap.id X) x) :=
    fun x => hF.1 (p x)
  let D : C(I × X, X) := hp.liftHomotopy B (ContinuousMap.id X) hB
  let L : C(X × I, X) :=
    ⟨fun a => D (a.2, a.1),
      D.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let γ (x : X) : C(I, Y) :=
    B.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I x))
  have hzero : ∀ x, L (x, 0) = x :=
    fun x => hp.liftPath_zero (γ x) x (hB x)
  have hproj : ∀ (x : X) (t : I), p (L (x, t)) = F (p x, t) :=
    fun x t => congrFun (hp.liftPath_lifts (γ x) x (hB x)) t
  refine ⟨L, ⟨hzero, hproj⟩, ⟨hzero, ?_, ?_⟩, ?_⟩
  · intro x
    change p (L (x, 1)) ∈ A
    rw [hproj]
    exact hF.2.1 (p x)
  · intro x hx t
    have he : p ∘ (fun s : I => L (x, s)) = p ∘ (fun _ : I => x) :=
      funext fun s => (hproj x s).trans (hF.2.2 (p x) hx s)
    have hconst : Continuous (fun _ : I => x) := continuous_const
    exact congrFun (hp.eq_of_comp_eq (continuousSlice L x) hconst he 0 (hzero x)) t
  · intro M hM
    apply ContinuousMap.ext
    rintro ⟨x, t⟩
    have he : p ∘ (fun s : I => M (x, s)) = p ∘ (fun s : I => L (x, s)) :=
      funext fun s => (hM.2 x s).trans (hproj x s).symm
    exact congrFun (hp.eq_of_comp_eq (continuousSlice M x) (continuousSlice L x)
      he 0 ((hM.1 x).trans (hzero x).symm)) t

private lemma connectedOfStrong {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {A : Set X} {L : C(X × I, X)} (h : IsStrongDeformation A L) : IsConnected A := by
  have hr : Set.range (fun x => L (x, 1)) = A := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact h.2.1 y
    · intro hx
      exact ⟨x, h.2.2 x hx 1⟩
  have hc : Continuous (fun x : X => L (x, 1)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  rw [← hr]
  exact isConnected_range hc

/-- The subgroup `(S¹)^r` of `(ℂˣ)^r`, in unit-modulus coordinates. -/
def unitTorus (r : ℕ) : Subgroup (Fin r → ℂˣ) where
  carrier := {z | ∀ i, ‖(z i : ℂ)‖ = 1}
  one_mem' := by
    intro i
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  mul_mem' := by
    intro z w hz hw i
    change ‖(z i : ℂ) * (w i : ℂ)‖ = 1
    rw [norm_mul, hz i, hw i, one_mul]
  inv_mem' := by
    intro z hz i
    have h : ‖(((z i)⁻¹ : ℂˣ) : ℂ) * (z i : ℂ)‖ = ‖(1 : ℂ)‖ :=
      congrArg (fun a : ℂ => ‖a‖) (z i).inv_val
    rw [norm_mul, hz i, mul_one, norm_one] at h
    exact h

/-- The positive real scalar is `|z|^(-t)`, written using the real logarithm. -/
def radial (z : ℂˣ) (t : I) : ℂˣ :=
  Units.mk0 (Real.exp (-(t : ℝ) * Real.log ‖(z : ℂ)‖) • (z : ℂ))
    (smul_ne_zero (Real.exp_pos _).ne' z.ne_zero)

private lemma radialZero (z : ℂˣ) : radial z 0 = z := by
  apply Units.ext
  change Real.exp (-(0 : ℝ) * Real.log ‖(z : ℂ)‖) • (z : ℂ) = (z : ℂ)
  rw [neg_zero, zero_mul, Real.exp_zero, one_smul]

private lemma radialFixed (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) (t : I) :
    radial z t = z := by
  apply Units.ext
  change Real.exp (-(t : ℝ) * Real.log ‖(z : ℂ)‖) • (z : ℂ) = (z : ℂ)
  rw [hz, Real.log_one, mul_zero, Real.exp_zero, one_smul]

private lemma radialOne (z : ℂˣ) : ‖(radial z 1 : ℂ)‖ = 1 := by
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  change ‖Real.exp (-(1 : ℝ) * Real.log ‖(z : ℂ)‖) • (z : ℂ)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul,
    Real.exp_neg, Real.exp_log hz, inv_mul_cancel₀ hz.ne']

private lemma continuousRadial : Continuous (fun a : ℂˣ × I => radial a.1 a.2) := by
  have hz : Continuous (fun a : ℂˣ × I => (a.1 : ℂ)) :=
    Units.continuous_val.comp continuous_fst
  have ht : Continuous (fun a : ℂˣ × I => (a.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hl : Continuous (fun a : ℂˣ × I => Real.log ‖(a.1 : ℂ)‖) :=
    hz.norm.log (fun a => (norm_pos_iff.mpr a.1.ne_zero).ne')
  have hv : Continuous (fun a : ℂˣ × I => (radial a.1 a.2 : ℂ)) :=
    (Real.continuous_exp.comp (ht.neg.mul hl)).smul hz
  have hi : Continuous (fun a : ℂˣ × I => (radial a.1 a.2 : ℂ)⁻¹) :=
    hv.inv₀ (fun a => (radial a.1 a.2).ne_zero)
  rw [Units.continuous_iff]
  exact ⟨hv, hi⟩

/-- Joint continuity of coordinatewise homotopies with a shared time variable. -/
private lemma continuousProduct {X : Type*} [TopologicalSpace X]
    {G : Type*} [TopologicalSpace G] (r : ℕ) (f : X → I → X)
    (hf : Continuous (fun b : X × I => f b.1 b.2)) (L : C(G × I, G)) :
    Continuous (fun a : ((Fin r → X) × G) × I =>
      ((fun i : Fin r => f (a.1.1 i) a.2), L (a.1.2, a.2))) := by
  have ha : Continuous (fun a : ((Fin r → X) × G) × I => a.1) :=
    continuous_fst
  have ht : Continuous (fun a : ((Fin r → X) × G) × I => a.2) :=
    continuous_snd
  have hz : Continuous (fun a : ((Fin r → X) × G) × I => a.1.1) :=
    continuous_fst.comp ha
  have hg : Continuous (fun a : ((Fin r → X) × G) × I => a.1.2) :=
    continuous_snd.comp ha
  have hpi : Continuous (fun a : ((Fin r → X) × G) × I =>
      fun i : Fin r => f (a.1.1 i) a.2) := by
    apply continuous_pi
    intro i
    have he : Continuous (fun z : Fin r → X => z i) := continuous_apply i
    have hi : Continuous (fun a : ((Fin r → X) × G) × I => a.1.1 i) :=
      he.comp hz
    exact hf.comp (hi.prodMk ht)
  have hL : Continuous (fun a : ((Fin r → X) × G) × I => L (a.1.2, a.2)) :=
    L.continuous.comp (hg.prodMk ht)
  exact hpi.prodMk hL

/-- Coordinatewise radial deformation together with the lifted deformation.
The function space on `Fin 0` gives the empty product as well. -/
def productHomotopy {G : Type*} [TopologicalSpace G]
    (r : ℕ) (L : C(G × I, G)) :
    C(((Fin r → ℂˣ) × G) × I, (Fin r → ℂˣ) × G) where
  toFun a := ((fun i => radial (a.1.1 i) a.2), L (a.1.2, a.2))
  continuous_toFun := continuousProduct r radial continuousRadial L

private lemma productStrong {G : Type*} [Group G] [TopologicalSpace G]
    (r : ℕ) (U : Subgroup G) {L : C(G × I, G)}
    (hL : IsStrongDeformation (U : Set G) L) :
    IsStrongDeformation ((unitTorus r).prod U : Set ((Fin r → ℂˣ) × G))
      (productHomotopy r L) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, g⟩
    change ((fun i => radial (z i) 0), L (g, 0)) = (z, g)
    exact Prod.ext (funext fun i => radialZero (z i)) (hL.1 g)
  · rintro ⟨z, g⟩
    change (∀ i, ‖(radial (z i) 1 : ℂ)‖ = 1) ∧ L (g, 1) ∈ U
    exact ⟨fun i => radialOne (z i), hL.2.1 g⟩
  · rintro ⟨z, g⟩ h t
    change (∀ i, ‖(z i : ℂ)‖ = 1) ∧ g ∈ U at h
    change ((fun i => radial (z i) t), L (g, t)) = (z, g)
    exact Prod.ext (funext fun i => radialFixed (z i) (h.1 i) t)
      (hL.2.2 g h.2 t)

private lemma finiteInclusion {G : Type*} [Group G] {r : ℕ}
    {N U : Subgroup G} (hNU : N ≤ U)
    (Z : Subgroup ((Fin r → ℂˣ) × G)) (hfin : Finite Z)
    (hZ : Z ≤ (⊤ : Subgroup (Fin r → ℂˣ)).prod N) :
    Z ≤ (unitTorus r).prod U := by
  let _ : Finite Z := hfin
  intro a ha
  change (∀ i, ‖(a.1 i : ℂ)‖ = 1) ∧ a.2 ∈ U
  refine ⟨?_, hNU (hZ ha).2⟩
  intro i
  let x : Z := ⟨a, ha⟩
  let f : Z →* ℂ :=
    { toFun := fun u => (u.val.1 i : ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hn : 0 < orderOf x := orderOf_pos x
  have hp : f x ^ orderOf x = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have he : ‖f x‖ ^ orderOf x = (1 : ℝ) ^ orderOf x := by
    rw [← norm_pow, hp, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg (f x)) zero_le_one hn.ne').mp he

section Differential

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Ambient velocities at `x` of curves lying locally in `s`. The tangent
space of a manifold modelled on `E` is definitionally represented by `E`. -/
def curveVelocities {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (s : Set M) (x : M) : Set E :=
  {v | ∃ c : ℝ → M, c 0 = x ∧
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), c u ∈ s) ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v}

private lemma mapVelocities {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {P : Type*} [TopologicalSpace P] [ChartedSpace W P]
    (f : M → P) (x : M) (s : Set M) (t : Set P)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, W) f x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ s → f y ∈ t) :
    Set.MapsTo (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f x)
      (curveVelocities E s x) (curveVelocities W t (f x)) := by
  rintro v ⟨c, hzero, hc, hmem, hv⟩
  subst x
  have ht : Tendsto c (𝓝 0) (𝓝 (c 0)) := hc.continuousAt
  refine ⟨f ∘ c, rfl, hf.comp (0 : ℝ) hc, ?_, ?_⟩
  · filter_upwards [ht.eventually hm, hmem] with u hu hs using hu hs
  · rw [mfderiv_comp (0 : ℝ) hf hc]
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) f (c 0)) hv

private lemma inverseSpans {A : Set E} {B : Set W} (e : E ≃L[ℝ] W)
    (hf : Set.MapsTo e A B) (hb : Set.MapsTo e.symm B A) :
    A = e ⁻¹' B ∧
    Submodule.span ℝ A = (Submodule.span ℝ B).comap e.toLinearEquiv.toLinearMap := by
  constructor
  · apply Set.ext
    intro v
    change v ∈ A ↔ e v ∈ B
    constructor
    · exact fun hv => hf hv
    · intro hv
      have h := hb hv
      rw [e.symm_apply_apply] at h
      exact h
  · have hr : Submodule.span ℝ B ≤
        (Submodule.span ℝ A).comap e.symm.toLinearEquiv.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      intro w hw
      change e.symm w ∈ Submodule.span ℝ A
      exact Submodule.subset_span (hb hw)
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      intro v hv
      change e v ∈ Submodule.span ℝ B
      exact Submodule.subset_span (hf hv)
    · intro v hv
      change e v ∈ Submodule.span ℝ B at hv
      have h : e.symm (e v) ∈ Submodule.span ℝ A := hr hv
      rw [e.symm_apply_apply] at h
      exact h

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The carrier of the subgroup Lie algebra in the ambient identity tangent space. -/
def lieVectors (S : Subgroup G) : Set (TangentSpace 𝓘(ℝ, E) (1 : G)) :=
  curveVelocities E (S : Set G) (1 : G)

/-- The corresponding real tangent subspace. The pullback theorem below
also proves the equality on the original velocities before taking spans. -/
def lieSpace (S : Subgroup G) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) (1 : G)) :=
  Submodule.span ℝ (lieVectors E S)

/-- The local regular level-set convention for embedded Lie subgroups.
The `k` smooth real equations have surjective joint differential throughout
a neighborhood of each subgroup point. The subgroup operations are the
restrictions of the ambient real Lie group operations. -/
def IsEmbeddedLieSubgroup [FiniteDimensional ℝ E]
    [LieGroup 𝓘(ℝ, E) ∞ G] (S : Subgroup G) : Prop :=
  ∃ k : ℕ, ∀ a ∈ S, ∃ f : G → (Fin k → ℝ),
    ∀ᶠ y in 𝓝 a,
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ)) ∞ f y ∧
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ)) f y) ∧
      (y ∈ S ↔ f y = 0)

variable {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace W H]

private lemma lieComap [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, W) ∞ H]
    (p : G →* H) (K : Subgroup H)
    (hp : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (p : G → H) (1 : G)) :
    lieVectors E (K.comap p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (p : G → H) (1 : G)) ⁻¹' lieVectors W K ∧
    lieSpace E (K.comap p) = (lieSpace W K).comap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (p : G → H) (1 : G)).toLinearMap := by
  let e : E ≃L[ℝ] W := hp.mfderivToContinuousLinearEquiv (by simp)
  let q : H → G := hp.localInverse
  have hq : q (p 1) = 1 := hp.localInverse_left_inv hp.localInverse_mem_target
  have hm : ∀ᶠ y in 𝓝 (p 1), y ∈ K → q y ∈ K.comap p := by
    filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
    intro hK
    change p (q y) = y at hy
    change p (q y) ∈ K
    rw [hy]
    exact hK
  have hf : Set.MapsTo e (curveVelocities E (K.comap p : Set G) 1)
      (curveVelocities W (K : Set H) (p 1)) :=
    mapVelocities E W (p : G → H) 1 (K.comap p : Set G) (K : Set H)
      (hp.mdifferentiableAt (by simp)) (Filter.Eventually.of_forall (fun _ h => h))
  -- The inverse differential is realized by the actual local inverse of p.
  have hb : Set.MapsTo e.symm (curveVelocities W (K : Set H) (p 1))
      (curveVelocities E (K.comap p : Set G) (q (p 1))) :=
    mapVelocities W E q (p 1) (K : Set H) (K.comap p : Set G)
      (hp.mdifferentiableAt_localInverse (by simp)) hm
  rw [map_one p] at hf
  rw [hq, map_one p] at hb
  exact inverseSpans E W e hf hb

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
variable [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, W) ∞ H]

private lemma embeddedComap (p : G →* H)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (p : G → H))
    (hl : ∀ x : G, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (p : G → H) x)
    (K : Subgroup H) (hK : IsEmbeddedLieSubgroup W K) :
    IsEmbeddedLieSubgroup E (K.comap p) := by
  obtain ⟨k, hk⟩ := hK
  refine ⟨k, ?_⟩
  intro x hx
  obtain ⟨f, hf⟩ := hk (p x) hx
  refine ⟨f ∘ (p : G → H), ?_⟩
  have ht : Tendsto (p : G → H) (𝓝 x) (𝓝 (p x)) := (hs x).continuousAt
  filter_upwards [ht.eventually hf] with y hy
  refine ⟨hy.1.comp y (hs y), ?_, hy.2.2⟩
  rw [mfderiv_comp y (hy.1.mdifferentiableAt (by simp))
    ((hl y).mdifferentiableAt (by simp))]
  exact hy.2.1.comp ((hl y).mfderivToContinuousLinearEquiv (by simp)).surjective

/-- The inverse-image subgroup, its identity tangent space, the unique lifted
strong deformation, and the simultaneous assertion for every torus rank.
Finite subgroups of the indicated kernel product are expressed as ambient
subgroups contained in that product. -/
theorem liftAndAdjoinTori [ConnectedSpace G]
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (p : G → H))
    (hl : ∀ x : G, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ (p : G → H) x)
    (K : Subgroup H) (hclosed : IsClosed (K : Set H))
    (hK : IsEmbeddedLieSubgroup W K)
    (F : C(H × I, H)) (hF : IsStrongDeformation (K : Set H) F) :
    IsClosed (K.comap p : Set G) ∧
    IsConnected (K.comap p : Set G) ∧
    IsEmbeddedLieSubgroup E (K.comap p) ∧
    p.ker ≤ K.comap p ∧
    lieVectors E (K.comap p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (p : G → H) (1 : G)) ⁻¹' lieVectors W K ∧
    lieSpace E (K.comap p) = (lieSpace W K).comap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (p : G → H) (1 : G)).toLinearMap ∧
    ∃ L : C(G × I, G), LiftsFromIdentity (p : G → H) F L ∧
      IsStrongDeformation (K.comap p : Set G) L ∧
      (∀ M : C(G × I, G), LiftsFromIdentity (p : G → H) F M → M = L) ∧
      ∀ r : ℕ,
        IsStrongDeformation
          ((unitTorus r).prod (K.comap p) : Set ((Fin r → ℂˣ) × G))
          (productHomotopy r L) ∧
        ∀ Z : Subgroup ((Fin r → ℂˣ) × G), Finite Z →
          Z ≤ (⊤ : Subgroup (Fin r → ℂˣ)).prod p.ker →
          Z ≤ (unitTorus r).prod (K.comap p) := by
  obtain ⟨L, hlift, hL, huniq⟩ := liftDeformation hp hs.continuous hF
  have hU : IsStrongDeformation (K.comap p : Set G) L := hL
  have hker : p.ker ≤ K.comap p := by
    intro g hg
    have hpg : p g = 1 := hg
    change p g ∈ K
    rw [hpg]
    exact K.one_mem
  obtain ⟨hv, hd⟩ := lieComap E W p K (hl 1)
  refine ⟨hclosed.preimage hs.continuous, connectedOfStrong hU,
    embeddedComap E W p hs hl K hK, hker, hv, hd, ?_⟩
  refine ⟨L, hlift, hU, huniq, ?_⟩
  intro r
  refine ⟨productStrong r (K.comap p) hU, ?_⟩
  intro Z hZ hsub
  exact finiteInclusion hker Z hZ hsub

end Differential

end NzLean.Algebra.CoveringRetractionAndTorusProduct

end
