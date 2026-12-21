import NonlinearBKNMorphism.Geometry.Correspondence.GraphEnergies
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedDegree
import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

/-!
# Continuity of the two normal energies of an immersed family

The vertical tangent is the image of the kernel of a submersion. A Lagrange
multiplier enforces this kernel constraint in a nonsingular linear system.
This gives the projected pairings without a choice of horizontal splitting.
The contraction can then be made in any pointwise unitary frame.
-/

noncomputable section
open scoped Manifold ContDiff
open Matrix Topology Filter

namespace NonlinearBKNMorphism.Graphs.LocalMetric

section Inverse

variable {X U ι : Type*} [TopologicalSpace X] {x : X} [AddCommGroup U] [Module ℝ U]
    [Fintype ι] [DecidableEq ι]

/-- Solving a nonsingular real bilinear system in varying bases. -/
private theorem continuousAt_solution (G : X → U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (b : X → Module.Basis ι ℝ U) (hG : ∀ y v, (∀ w, G y w v = 0) → v = 0)
    (cg : ∀ i j, ContinuousAt (fun y => G y (b y i) (b y j)) x)
    (v : X → U) (f : X → U →ₗ[ℝ] ℝ)
    (cv : ∀ i, ContinuousAt (fun y => G y (b y i) (v y)) x)
    (cf : ∀ i, ContinuousAt (fun y => f y (b y i)) x) :
    ContinuousAt (fun y => f y (v y)) x := by
  let M := fun y => gram (G y) (b y)
  have unit (y : X) : IsUnit (M y).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro c d h
    apply (b y).equivFun.symm.injective
    apply sub_eq_zero.mp
    apply hG
    have eq : (G y).flip ((b y).equivFun.symm c - (b y).equivFun.symm d) = 0 := by
      apply (b y).ext
      intro i
      rw [LinearMap.flip_apply, map_sub, ← gram_mul, ← gram_mul, h, sub_self]
      rfl
    exact fun w => LinearMap.congr_fun eq w
  have cm : ContinuousAt M x := continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => cg i j
  have ci : ContinuousAt (fun y => (M y)⁻¹) x := by
    apply ContinuousAt.comp (continuousAt_matrix_inv (M x) _) cm
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (unit x).ne_zero
  have eq (y : X) : f y (v y) =
      ∑ i, ∑ j, (M y)⁻¹ i j * G y (b y j) (v y) * f y (b y i) := by
    have e : (fun j => G y (b y j) (v y)) = M y *ᵥ (b y).equivFun (v y) := by
      funext j
      rw [show M y = _ from rfl, gram_mul, LinearEquiv.symm_apply_apply]
    have s : ∑ i, (∑ j, (M y)⁻¹ i j * G y (b y j) (v y)) • b y i = v y := by
      change ∑ i, ((M y)⁻¹ *ᵥ (fun j => G y (b y j) (v y))) i • b y i = v y
      rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (unit y), Matrix.one_mulVec,
        ← (b y).equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul] using (congrArg (f y) s).symm
  simp only [eq]
  exact continuousAt_sum fun i => continuousAt_sum fun j =>
    ((continuousAt_pi.mp (continuousAt_pi.mp ci i) j).mul (cv j)).mul (cf i)

end Inverse

section Constraint

variable {D B : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B]

private abbrev Mult (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] :=
  B →ₗ[ℝ] ℝ

private def system {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : D →ₗ[ℝ] E) (p : D →ₗ[ℝ] B) :
    D × Mult B →ₗ[ℝ] D × Mult B →ₗ[ℝ] ℝ :=
  let i := LinearMap.fst ℝ D (Mult B)
  let j := LinearMap.snd ℝ D (Mult B)
  let q := j.compl₂ (p.comp i)
  (realDot _).compl₁₂ (L.comp i) (L.comp i) + q + q.flip

omit [FiniteDimensional ℝ B] in
private theorem system_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : D →ₗ[ℝ] E) (p : D →ₗ[ℝ] B) (u v : D × Mult B) :
    system L p u v = realDot _ (L u.1) (L v.1) + u.2 (p v.1) + v.2 (p u.1) := rfl

private theorem system_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : D →ₗ[ℝ] E) (p : D →ₗ[ℝ] B) (surj : Function.Surjective p)
    (inj : ∀ v, p v = 0 → L v = 0 → v = 0) :
    ∀ v, (∀ u, system L p u v = 0) → v = 0 := by
  rintro ⟨v,r⟩ h
  have hp : p v = 0 := by
    apply (Module.finBasis ℝ B).ext_elem
    intro i
    simpa only [system_apply, map_zero, LinearMap.zero_apply, zero_add, add_zero,
      Module.Basis.coord_apply, Finsupp.zero_apply] using
      h (0,(Module.finBasis ℝ B).coord i)
  have hv : v = 0 := by
    apply inj v hp
    have hh := h (v,0)
    simp only [system_apply, hp, map_zero, add_zero, realDot_apply] at hh
    rw [show (inner ℂ (L v) (L v)).re = ‖L v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  subst v
  suffices r = 0 by rw [this]; rfl
  ext b
  obtain ⟨u,rfl⟩ := surj b
  simpa only [system_apply, map_zero, LinearMap.zero_apply, zero_add, add_zero] using h (u,0)

variable {X : Type*} [TopologicalSpace X] {x : X}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : X → Type*} [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℂ (E y)]

/-- Continuous pairings after projection onto the image of a varying kernel. -/
theorem continuousAt_kernel_projection (b : X → Module.Basis ι ℝ D)
    (p : X → D →ₗ[ℝ] B) (L : (y : X) → D →ₗ[ℝ] E y)
    (S : (y : X) → Submodule ℂ (E y)) [∀ y, (S y).HasOrthogonalProjection]
    (surj : ∀ y, Function.Surjective (p y))
    (inj : ∀ y v, p y v = 0 → L y v = 0 → v = 0)
    (mem : ∀ y z, z ∈ S y ↔ ∃ v, p y v = 0 ∧ L y v = z)
    (cp : ∀ i, ContinuousAt (fun y => p y (b y i)) x)
    (cl : ∀ i j, ContinuousAt (fun y => realDot _ (L y (b y i)) (L y (b y j))) x)
    (a c : (y : X) → E y)
    (ca : ∀ i, ContinuousAt (fun y => realDot _ (L y (b y i)) (a y)) x)
    (cc : ∀ i, ContinuousAt (fun y => realDot _ (L y (b y i)) (c y)) x) :
    ContinuousAt (fun y =>
      realDot _ ((S y).starProjection (a y)) ((S y).starProjection (c y))) x := by
  let G := fun y => system (L y) (p y)
  let d := Module.finBasis ℝ (Mult B)
  let e := fun y => (b y).prod d
  have cg (i j) : ContinuousAt (fun y => G y (e y i) (e y j)) x := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [G, system_apply, e] using cl i j
      | inr j => simpa [G, system_apply, e, Function.comp_def] using
          ((d j).continuous_of_finiteDimensional.continuousAt.comp (cp i))
    | inr i =>
      cases j with
      | inl j => simpa [G, system_apply, e, Function.comp_def] using
          ((d i).continuous_of_finiteDimensional.continuousAt.comp (cp j))
      | inr j => simp [G, system_apply, e, continuousAt_const]
  choose v hv hz using fun y => (mem y _).mp
    (show (S y).starProjection (a y) ∈ S y from ((S y).orthogonalProjectionOnto (a y)).property)
  let t := fun y => ((realDot _).flip (a y - L y (v y))).comp (L y)
  have ht (y) : LinearMap.ker (p y) ≤ LinearMap.ker (t y) := by
    intro u hu
    change realDot _ (L y u) (a y - L y (v y)) = 0
    rw [map_sub, hz, realDot_apply, realDot_apply, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((mem y _).mpr ⟨u,hu,rfl⟩), sub_self]
  let r := fun y => LinearMap.liftOfSurjective (surj y) ⟨t y,ht y⟩
  let w := fun y => (v y, r y)
  let f := fun y => ((realDot _).flip (c y)).comp ((L y).comp (LinearMap.fst ℝ D (Mult B)))
  have rhs (y) (u) : G y u (w y) = realDot _ (L y u.1) (a y) := by
    rw [system_apply]
    change realDot _ (L y u.1) (L y (v y)) + u.2 (p y (v y)) + r y (p y u.1) = _
    have eq : r y (p y u.1) = t y u.1 := LinearMap.equivOfSurjective_apply _ (ht y)
    rw [hv, map_zero, add_zero, eq]
    change _ + realDot _ (L y u.1) (a y - L y (v y)) = _
    rw [map_sub, add_sub_cancel]
  have cw (i) : ContinuousAt (fun y => G y (e y i) (w y)) x := by
    cases i with
    | inl i => simpa [rhs, e] using ca i
    | inr i => simp [rhs, e, continuousAt_const]
  have cf (i) : ContinuousAt (fun y => f y (e y i)) x := by
    cases i with
    | inl i => simpa [f, e] using cc i
    | inr i => simp [f, e, continuousAt_const]
  refine (continuousAt_solution G e (fun y => system_injective _ _ (surj y) (inj y))
    cg w f cw cf).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change _ = realDot _ (L y (v y)) (c y)
  dsimp only
  rw [hz, realDot_apply, realDot_apply, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr
      (show (S y).starProjection (a y) ∈ S y from ((S y).orthogonalProjectionOnto (a y)).property)]

end Constraint

end NonlinearBKNMorphism.Graphs.LocalMetric

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}


namespace ImmersedFamily

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Hermitian _ (P.J x)}
    {e : (x : X) → Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : ImmersedFamily I D T) (d : FactorData I θ H m e Ω ζ L)
    {a n : ℕ}

local notation "J" => F.jet θ H e



open Graphs.LocalMetric

section Geometry

variable (res : ∀ x (v w : verticalSpace B V P.f x), Ω x v.val w.val = ((m x).form v w).im)

variable [IsManifold 𝓘(ℝ,D) ∞ T]

local notation "TT" => TangentBundle 𝓘(ℝ,D) T
local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X

variable (f : T → Module.Basis (Fin n) ℂ D) (r : ContinuousData I θ H Ω)

omit [IsScalarTower ℝ ℂ D] in
private theorem derivative_continuous {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y, F.du y (a y)⟩ : TX)) x :=
  (F.smooth.continuous_tangentMap (by simp)).continuousAt.comp ha

/- The base derivative, expressed in a single local trivialization. -/
omit [IsScalarTower ℝ ℂ D] in
private theorem local_projection [IsManifold 𝓘(ℝ,B) ∞ S] (x : T) :
    ∃ p : T → D →ₗ[ℝ] B, (∀ y, Function.Surjective (p y)) ∧
      (∀ y v, p y v = 0 ↔ F.π y v = 0) ∧
      ∀ a : T → D, ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x →
        ContinuousAt (fun y => p y (a y)) x := by
  classical
  let s := P.f ∘ F.u
  let t := trivializationAt B (TangentSpace 𝓘(ℝ,B)) (s x)
  let u := fun y => if hy : s y ∈ t.baseSet then t.linearEquivAt ℝ (s y) hy else
    (trivializationAt B (TangentSpace 𝓘(ℝ,B)) (s y)).linearEquivAt ℝ (s y)
      (FiberBundle.mem_baseSet_trivializationAt B (TangentSpace 𝓘(ℝ,B)) (s y))
  refine ⟨fun y => (u y).toLinearMap.comp ((F.π y).restrictScalars ℝ),
    fun y => (u y).surjective.comp (F.onto y),
    fun y v => (u y).map_eq_zero_iff, ?_⟩
  intro a ha
  have h : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ s := P.smooth.comp F.smooth
  have hs : ContinuousAt
      (fun y => (⟨s y,F.π y (a y)⟩ : TangentBundle 𝓘(ℝ,B) S)) x := by
    simp only [F.projection]
    exact (h.continuous_tangentMap (by simp)).continuousAt.comp ha
  rw [FiberBundle.continuousAt_totalSpace] at hs
  refine hs.2.congr_of_eventuallyEq ?_
  filter_upwards [h.continuous.continuousAt (t.open_baseSet.mem_nhds
    (show s x ∈ t.baseSet from FiberBundle.mem_baseSet_trivializationAt _ _ _))] with y hy
  change u y (F.π y (a y)) = (t ⟨s y, F.π y (a y)⟩).2
  change s y ∈ t.baseSet at hy
  have heq : u y = t.linearEquivAt ℝ (s y) hy := by simp only [u, dite_eq_left hy]
  rw [heq]
  exact Bundle.Trivialization.linearEquivAt_apply t (s y) hy (F.π y (a y))

/-- The ambient vertical differential relative to the given connection. -/
private def vert (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x)) (y : T) : D →ₗ[ℝ] F.Space y :=
  (e (F.u y)).toEuclidean.toLinearMap.comp (F.derivative H y)

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_apply (y : T) (v : D) :
    F.inclusion e y (F.vert H e y v) = (H.verticalMap (F.u y) (F.du y v)).val := by
  change F.inclusion _ _ ((e (F.u y)).toEuclidean (F.derivative H y v)) = _
  rw [F.iota_coord, F.derivative_val, Horizontal.verticalMap_apply, F.project]

include r in
private theorem vert_continuous {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (F.vert H e y (a y))⟩ : TX)) x := by
  simp only [F.vert_apply]
  exact r.vertical.continuousAt.comp (F.derivative_continuous ha)

omit [IsScalarTower ℝ ℂ D] [IsManifold 𝓘(ℝ,D) ∞ T] in
include res r in
private theorem continuous_dot {x : T} {a b : (y : T) → F.Space y}
    (ha : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (a y)⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (b y)⟩ : TX)) x) :
    ContinuousAt (fun y => realDot _ (a y) (b y)) x := by
  have h := r.hermitian res (p := F.u)
    (a := fun y => (e (F.u y)).toEuclidean.symm (a y))
    (b := fun y => (e (F.u y)).toEuclidean.symm (b y)) ha hb
  simp only [← Hermitian.Model.isometric (e (F.u _)), LinearEquiv.apply_symm_apply] at h
  exact Complex.continuous_re.continuousAt.comp h

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_injective (y : T) (v : D) (hv : F.π y v = 0)
    (hz : F.vert H e y v = 0) : v = 0 := by
  change (e (F.u y)).toEuclidean (F.derivative H y v) = 0 at hz
  have h := (e (F.u y)).toEuclidean.map_eq_zero_iff.mp hz
  exact F.immersion y v hv ((F.vertical_val H y v hv).symm.trans (congrArg Subtype.val h))

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_mem (y : T) (z : F.Space y) :
    z ∈ ((J) y).tangent ↔ ∃ v, F.π y v = 0 ∧ F.vert H e y v = z := by
  rw [F.tangent_iff]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have he : F.inclusion e y (F.vert H e y v) = F.du y v :=
    (F.iota_coord e y (F.derivative H y v)).trans (F.vertical_val H y v hv)
  rw [← he]
  exact (F.iota_injective e y).eq_iff

include res r in
/-- The tangential projection has continuous pairings, without
continuity assumptions on the chosen ambient unitary coordinates. -/
theorem continuous_projected [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ D]
    {x : T} {a b : (y : T) → F.Space y}
    (ha : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (a y)⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (b y)⟩ : TX)) x) :
    ContinuousAt (fun y => realDot _
      (((J) y).tangent.starProjection (a y)) (((J) y).tangent.starProjection (b y))) x := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  obtain ⟨p,hs,hk,hp⟩ := F.local_projection x
  obtain ⟨c,hc⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) x
  let u (i) (y : T) := F.vert H e y (c y i)
  have cv (i) : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (u i y)⟩ : TX)) x :=
    F.vert_continuous (e := e) r (a := fun y => c y i) (hc i)
  have hv (y : T) (z : F.Space y) :
      z ∈ ((J) y).tangent ↔ ∃ v, p y v = 0 ∧ F.vert H e y v = z := by
    simp only [F.vert_mem, hk]
  exact continuousAt_kernel_projection (D := D) (B := B) (E := F.Space)
    (x := x) c p (F.vert H e) (fun y => ((J) y).tangent) hs
    (fun y v h => F.vert_injective (H := H) (e := e) y v ((hk y v).mp h)) hv
    (fun i => hp (fun y => c y i) (hc i))
    (fun i j => F.continuous_dot res r (a := u i) (b := u j) (cv i) (cv j)) a b
    (fun i => F.continuous_dot res r (a := u i) (b := a) (cv i) ha)
    (fun i => F.continuous_dot res r (a := u i) (b := b) (cv i) hb)


omit [IsManifold 𝓘(ℝ,D) ∞ T] [IsScalarTower ℝ ℂ D] in
private theorem iota_I (y : T) (v : F.Space y) :
    F.inclusion e y (Complex.I • v) = I.J (F.u y) (F.inclusion e y v) := by
  obtain ⟨a, rfl⟩ := (e (F.u y)).toEuclidean.surjective v
  rw [← Hermitian.Model.complex, F.iota_coord, F.iota_coord, I.vertical]

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_eq (y : T) (v : D) :
    F.vert H e y v = ((J) y).A v - ((J) y).K (F.π y v) := by
  apply F.iota_injective e y
  rw [map_sub, F.vert_apply, Horizontal.verticalMap_apply, F.project, F.iota_A]
  change _ = _ - F.inclusion e y ((e (F.u y)).toEuclidean (shift I θ H (F.u y) (F.π y v)))
  rw [F.iota_coord]
  change _ = _ - (H.lift (F.u y) (F.π y v) - (H.unshift I θ).lift (F.u y) (F.π y v))
  abel

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_t (y : T) (v : D) :
    F.inclusion e y (((J) y).op.t v) = (θ.theta (F.u y) (F.π y v)).val := by
  change F.inclusion e y (TypeParts.hol ((J) y).K (F.π y v)) = _
  rw [(F.shift_parts θ H e y _).1, F.iota_coord]

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_p (y : T) (v : D) :
    F.inclusion e y (((J) y).op.p v) =
    (2 : ℝ)⁻¹ • (F.inclusion e y (F.vert H e y v) -
      I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • v)))) +
    F.inclusion e y (((J) y).op.t v) := by
  rw [← F.iota_I, ← map_sub, ← map_smul, ← map_add, F.vert_eq (θ := θ), F.vert_eq (θ := θ), map_smul (F.π y)]
  apply congrArg (F.inclusion e y)
  change (2 : ℝ)⁻¹ • (((J) y).A v - Complex.I • ((J) y).A (Complex.I • v)) =
    _ + (2 : ℝ)⁻¹ • (((J) y).K (F.π y v) - Complex.I • ((J) y).K (Complex.I • F.π y v))
  rw [smul_sub Complex.I]
  module

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_b (y : T) (v : D) :
    F.inclusion e y (((J) y).op.b v) =
    F.inclusion e y (((J) y).op.q v) -
    (2 : ℝ)⁻¹ • (F.inclusion e y (F.vert H e y v) +
      I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • v)))) := by
  rw [← F.iota_I, ← map_add, ← map_smul, ← map_sub, F.vert_eq (θ := θ), F.vert_eq (θ := θ), map_smul (F.π y)]
  apply congrArg (F.inclusion e y)
  change (2 : ℝ)⁻¹ • (((J) y).K (F.π y v) + Complex.I • ((J) y).K (Complex.I • F.π y v)) =
    (2 : ℝ)⁻¹ • (((J) y).A v + Complex.I • ((J) y).A (Complex.I • v)) - _
  rw [smul_sub Complex.I]
  module

variable [IsManifold 𝓘(ℂ,D) 1 T]

include r in
private theorem coefficients {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.p (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.b (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.q (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.t (a y))⟩ : TX)) x := by
  have hi := MetricTensor.continuousAt_smul x Complex.I a ha
  have hu := F.derivative_continuous ha
  have hv : ContinuousAt (fun y =>
      (⟨F.u y,I.J (F.u y) (F.du y (Complex.I • a y))⟩ : TX)) x :=
    r.complex.continuousAt.comp (F.derivative_continuous hi)
  have hq : ContinuousAt (fun y =>
      (⟨F.u y,F.inclusion e y (((J) y).op.q (a y))⟩ : TX)) x := by
    simp only [F.iota_q]
    rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hu hv ⊢
    simp only [map_add, map_smul]
    exact (continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hu.add hv)
  have ht : ContinuousAt (fun y =>
      (⟨F.u y,F.inclusion e y (((J) y).op.t (a y))⟩ : TX)) x := by
    simp only [F.iota_t, ← F.project]
    exact r.field.continuousAt.comp hu
  refine ⟨?_,?_,hq,ht⟩
  all_goals
    have hd := F.vert_continuous (e := e) r ha
    have he : ContinuousAt (fun y =>
        (⟨F.u y,I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • a y)))⟩ : TX)) x :=
      r.complex.continuousAt.comp (F.vert_continuous (e := e) r hi)
    rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hd he hq ht ⊢
  · simp only [F.iota_p, map_add, map_smul, map_sub]
    exact ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hd.sub he)).add ht
  · simp only [F.iota_b, map_sub, map_smul, map_add]
    exact hq.sub ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hd.add he))


variable [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ D]
    (g : MetricTensor D T)
    (unit : ∀ y i j, g.form y (realFrame (f y) i) (realFrame (f y) j) =
      if i = j then 1 else 0)

omit [IsManifold 𝓘(ℂ,D) 1 T] in
include res r unit in
private theorem continuous_normal_trace (M : (y : T) → D →ₗ[ℝ] F.Space y)
    (reg : ∀ (x : T) (a : T → D), ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x →
      ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (M y (a y))⟩ : TX)) x)
    (k : ℂ) (hk : ‖k‖ = 1) (rotate : ∀ y v, M y (Complex.I • v) = k • M y v) :
    Continuous (fun y => ∑ i, ‖((J) y).tangentᗮ.starProjection (M y (f y i))‖ ^ 2) := by
  let R := fun y => (((J) y).tangent.starProjection.toLinearMap.restrictScalars ℝ).comp (M y)
  let A := fun y => (realDot _).compl₁₂ (M y) (M y) - (realDot _).compl₁₂ (R y) (R y)
  have eq (y : T) (v : D) : A y v v =
      ‖((J) y).tangentᗮ.starProjection (M y v)‖ ^ 2 := by
    change realDot _ (M y v) (M y v) - realDot _ (R y v) (R y v) = _
    rw [realDot_apply, realDot_apply,
      show (inner ℂ (M y v) (M y v)).re = ‖M y v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      show (inner ℂ (R y v) (R y v)).re = ‖((J) y).tangent.starProjection (M y v)‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) (R y v)]
    linarith only [((J) y).tangent.norm_sq_eq_add_norm_sq_starProjection (M y v)]
  have rot (y : T) (v : D) : A y (Complex.I • v) (Complex.I • v) = A y v v := by
    rw [eq, eq, rotate, map_smul, norm_smul, hk, one_mul]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨c,hc⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) x
  have hA (i j) : ContinuousAt (fun y => A y (c y i) (c y j)) x := by
    have h (i) := reg x (fun y => c y i) (hc i)
    let u (i) (y : T) := M y (c y i)
    exact (F.continuous_dot res r (a := u i) (b := u j) (h i) (h j)).sub
      (F.continuous_projected res r (a := u i) (b := u j) (h i) (h j))
  have ht := continuousAt_trace (T := fun _ : T => D) g.form c g.pos (x := x)
    (fun i j => g.regular x (fun y => c y i) (fun y => c y j) (hc i) (hc j))
    (fun y => realFrame (f y)) (fun y => unitary_expansion _ _ (unit y)) A hA
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr, rot] at ht
  simp only [eq] at ht
  refine (ht.div_const 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  ring

private def antiReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : D →ₗ⋆[ℂ] E) : D →ₗ[ℝ] E where
  toFun := A
  map_add' := map_add A
  map_smul' c v := by
    change A (c • v) = c • A v
    rw [← IsScalarTower.algebraMap_smul ℂ c, ← IsScalarTower.algebraMap_smul ℂ c,
      map_smulₛₗ]
    simp

local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)

include d r unit in
/-- The two scalar densities in the degree criterion are continuous. The
source frame may be chosen independently at every point. -/
theorem continuous_energies :
    Continuous (Frame.prime (N)) ∧ Continuous (Frame.doublePrime (N)) := by
  have hp := F.continuous_normal_trace d.res f r g unit
    (fun y => ((J) y).op.p.restrictScalars ℝ)
    (fun _ _ ha => (F.coefficients (e := e) r ha).1)
    Complex.I Complex.norm_I (fun y v => map_smul ((J) y).op.p _ _)
  have ht := F.continuous_normal_trace d.res f r g unit
    (fun y => ((J) y).op.t.restrictScalars ℝ)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.2.2)
    Complex.I Complex.norm_I (fun y v => map_smul ((J) y).op.t _ _)
  have hI : ‖-Complex.I‖ = 1 := (norm_neg _).trans Complex.norm_I
  have hq := F.continuous_normal_trace d.res f r g unit
    (fun y => antiReal ((J) y).op.q)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.2.1)
    (-Complex.I) hI (fun y v => by
      change ((J) y).op.q (Complex.I • v) = -Complex.I • ((J) y).op.q v
      rw [map_smulₛₗ, Complex.conj_I])
  have hb := F.continuous_normal_trace d.res f r g unit
    (fun y => antiReal ((J) y).op.b)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.1)
    (-Complex.I) hI (fun y v => by
      change ((J) y).op.b (Complex.I • v) = -Complex.I • ((J) y).op.b v
      rw [map_smulₛₗ, Complex.conj_I])
  constructor
  · refine (hp.add hb).congr fun y => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl
  · refine (hq.add ht).congr fun y => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl


include res r unit in
/-- The conjugate normal energy used in the second integral identity. -/
theorem continuous_conjugate_of_res : Continuous (Frame.conjugate (N)) := by
  let U := fun y => ((J) y).op.p.restrictScalars ℝ + ((J) y).op.t.restrictScalars ℝ
  let V₀ := fun y => antiReal ((J) y).op.q + antiReal ((J) y).op.b
  have hU : Continuous (fun y => ∑ i, ‖((J) y).tangentᗮ.starProjection (U y (f y i))‖ ^ 2) := by
    refine F.continuous_normal_trace res f r g unit U ?_ Complex.I Complex.norm_I ?_
    · intro x a ha
      obtain ⟨hp,_,_,ht⟩ := F.coefficients (e := e) r ha
      rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hp ht ⊢
      simp only [U, LinearMap.add_apply, map_add]
      exact hp.add ht
    · intro y v
      change ((J) y).op.p (Complex.I • v) + ((J) y).op.t (Complex.I • v) =
        Complex.I • (((J) y).op.p v + ((J) y).op.t v)
      rw [map_smul, map_smul, smul_add]
  have hV : Continuous (fun y => ∑ i, ‖((J) y).tangentᗮ.starProjection (V₀ y (f y i))‖ ^ 2) := by
    refine F.continuous_normal_trace res f r g unit V₀ ?_ (-Complex.I)
      ((norm_neg _).trans Complex.norm_I) ?_
    · intro x a ha
      obtain ⟨_,hb,hq,_⟩ := F.coefficients (e := e) r ha
      rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hb hq ⊢
      simp only [V₀, LinearMap.add_apply, map_add]
      exact hq.add hb
    · intro y v
      change ((J) y).op.q (Complex.I • v) + ((J) y).op.b (Complex.I • v) =
        -Complex.I • (((J) y).op.q v + ((J) y).op.b v)
      rw [map_smulₛₗ, map_smulₛₗ, Complex.conj_I, smul_add]
  refine (hU.add hV).congr fun y => ?_
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [U, V₀, LinearMap.add_apply, map_add]
  rfl

include d r unit in
theorem continuous_conjugate : Continuous (Frame.conjugate (N)) :=
  F.continuous_conjugate_of_res d.res f r g unit

variable [MeasurableSpace T] (μ : Measure T) [CompactSpace T] [OpensMeasurableSpace T]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

include d r unit in
/-- The degree identity and its vanishing criterion from continuous ambient
data and a continuous source metric. -/
theorem degree_criterion_of_continuous (hn : 0 < n) :
    ((∫ x, Frame.prime (N) x ∂μ) - (∫ x, Frame.doublePrime (N) x ∂μ) =
      (n : ℝ) * F.degree f μ θ H e Ω ζ) ∧
    (F.IsFlat H → F.degree f μ θ H e Ω ζ = 0) ∧
    (F.IsHiggs θ → 0 ≤ F.degree f μ θ H e Ω ζ ∧
      (F.IsFlat H ↔ F.degree f μ θ H e Ω ζ = 0)) := by
  obtain ⟨hp,hq⟩ := F.continuous_energies d f r g unit
  exact F.degree_criterion d f μ hn hp hq

end Geometry
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
end
