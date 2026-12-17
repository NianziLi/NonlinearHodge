import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleTwistingBundle
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # The normalized Hitchin twist as a diffeomorphism of the vertical bundle -/

noncomputable section

open Bundle Filter ContinuousLinearMap
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinTwist

variable {X M F : Type*} {E : X → Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace M X]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

local notation "IX" => 𝓘(ℝ,M)
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => ModelWithCorners.prod IX IF
local notation "IL" => 𝓘(ℝ,F →L[ℝ] F)

variable (A B : ∀ x, E x →L[ℝ] E x)

/-- The matrix of the twist and its inverse in any fixed trivialization
are the same polynomials in the two complex structure matrices. -/
theorem twist_inCoordinates_eventually (x : X) (sign : ℝ) :
    (fun y => inCoordinates F E F E x y x y
      ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ (E y) + sign • (A y).comp (B y)))) =ᶠ[𝓝 x]
    (fun y => (Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ F +
      sign • (inCoordinates F E F E x y x y (A y)).comp (inCoordinates F E F E x y x y (B y)))) := by
  let e := trivializationAt F E x
  have h : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  filter_upwards [h] with y hy
  simp only [inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    map_smul, map_add, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

variable {n : WithTop ℕ∞}

theorem twist_contMDiffInCoordinates (x : X) (sign : ℝ)
    (hA : ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (A y)) x)
    (hB : ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (B y)) x) :
    ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y
      ((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ (E y) + sign • (A y).comp (B y)))) x := by
  have hid : ContMDiffAt IX IL n (fun _ : X => ContinuousLinearMap.id ℝ F) x := contMDiffAt_const
  have hs : ContMDiffAt IX 𝓘(ℝ,ℝ) n (fun _ : X => sign) x := contMDiffAt_const
  have hc : ContMDiffAt IX 𝓘(ℝ,ℝ) n (fun _ : X => (Real.sqrt 2)⁻¹) x := contMDiffAt_const
  exact (hc.smul (hid.add (hs.smul (hA.clm_comp hB)))).congr_of_eventuallyEq
    (twist_inCoordinates_eventually A B x sign)

/-- Anticommuting fiberwise complex structures whose matrices are smooth
define a smooth normalized twist on the entire total space, over the
identity of the base. The inverse is smooth to the same order. -/
def bundleDiffeomorph
    (hA : ∀ x, ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (A y)) x)
    (hB : ∀ x, ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (B y)) x)
    (sqA : ∀ x v, A x (A x v) = -v) (sqB : ∀ x v, B x (B x v) = -v)
    (anti : ∀ x v, B x (A x v) = -(A x (B x v))) :
    Diffeomorph IE IE (TotalSpace F E) (TotalSpace F E) n := by
  let β x := twistEquiv (A x).toLinearMap (B x).toLinearMap (sqA x) (sqB x) (anti x)
  let e : TotalSpace F E ≃ TotalSpace F E :=
    { toFun := fun z => ⟨z.proj,β z.proj z.snd⟩
      invFun := fun z => ⟨z.proj,(β z.proj).symm z.snd⟩
      left_inv := fun z => by cases z; simp
      right_inv := fun z => by cases z; simp }
  have smooth (sign : ℝ) :
      ContMDiff IE IE n (fun z : TotalSpace F E => TotalSpace.mk' F z.proj
        (((Real.sqrt 2)⁻¹ • (ContinuousLinearMap.id ℝ (E z.proj) +
          sign • (A z.proj).comp (B z.proj))) z.snd)) := by
    intro z
    have hp : ContMDiffAt IE IX n (TotalSpace.proj : TotalSpace F E → X) z :=
      ((Bundle.contMDiffAt_totalSpace_iff (f := fun p : TotalSpace F E => p) (x₀ := z)).mp contMDiffAt_id).1
    have matrix := (twist_contMDiffInCoordinates A B z.proj sign (hA z.proj) (hB z.proj)).comp z hp
    exact ContMDiffAt.clm_apply_of_inCoordinates matrix contMDiffAt_id hp
  refine ⟨e,?_,?_⟩
  · convert smooth 1 using 1
    funext z
    change (TotalSpace.mk' F z.proj (twist (A z.proj).toLinearMap (B z.proj).toLinearMap z.snd)) = _
    simp [twist]
  · convert smooth (-1) using 1
    funext z
    change (TotalSpace.mk' F z.proj (inverse (A z.proj).toLinearMap (B z.proj).toLinearMap z.snd)) = _
    simp [inverse,sub_eq_add_neg]

/-- In the fiber over each point, the total-space diffeomorphism is the
normalized linear equivalence intertwining the given complex structures. -/
theorem bundleDiffeomorph_fiber
    (hA : ∀ x, ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (A y)) x)
    (hB : ∀ x, ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (B y)) x)
    (sqA : ∀ x v, A x (A x v) = -v) (sqB : ∀ x v, B x (B x v) = -v)
    (anti : ∀ x v, B x (A x v) = -(A x (B x v))) (x : X) :
    let e := bundleDiffeomorph A B hA hB sqA sqB anti
    let β := twistEquiv (A x).toLinearMap (B x).toLinearMap (sqA x) (sqB x) (anti x)
    (∀ v, e (TotalSpace.mk' F x v) = TotalSpace.mk' F x (β v)) ∧
      (∀ v, e.symm (TotalSpace.mk' F x v) = TotalSpace.mk' F x (β.symm v)) ∧
      (∀ v, β (A x v) = B x (β v)) ∧
      (A x = B x → β = LinearEquiv.refl ℝ (E x)) ∧
      (Nontrivial (E x) → A x ≠ B x) := by
  intro e β
  have h := SemisimpleEnergy.twistEquiv_effective
    (A x).toLinearMap (B x).toLinearMap (sqA x) (sqB x) (anti x)
  refine ⟨fun _ => rfl,fun _ => rfl,
    twist_intertwines (A x).toLinearMap (B x).toLinearMap (sqA x) (sqB x) (anti x),
    fun eq => h.1 (congrArg ContinuousLinearMap.toLinearMap eq),?_⟩
  intro ht eq
  exact h.2 ht (congrArg ContinuousLinearMap.toLinearMap eq)

section LocalMatrices

variable [ContMDiffVectorBundle n F E 𝓘(ℝ,M)]

/-- Smoothness of a field of fiber endomorphisms can be verified in
any smooth bundle chart containing the point. -/
theorem contMDiffInCoordinates_of_trivialization
    (x : X) (e : Trivialization F (TotalSpace.proj : TotalSpace F E → X))
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet)
    (h : ContMDiffAt IX IL n (fun y =>
      (e.continuousLinearMapAt ℝ y).comp ((A y).comp (e.symmL ℝ y))) x) :
    ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (A y)) x := by
  let e' := trivializationAt F E x
  have hx' : x ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have ef : ContMDiffAt IX IL n (fun y => (e.coordChangeL ℝ e' y : F →L[ℝ] F)) x :=
    (contMDiffOn_coordChangeL (IB := IX) (n := n) e e' x ⟨hx,hx'⟩).contMDiffAt
      ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hx,hx'⟩)
  have fe : ContMDiffAt IX IL n (fun y => (e'.coordChangeL ℝ e y : F →L[ℝ] F)) x :=
    (contMDiffOn_coordChangeL (IB := IX) (n := n) e' e x ⟨hx',hx⟩).contMDiffAt
      ((e'.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hx',hx⟩)
  apply (ef.clm_comp (h.clm_comp fe)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx,e'.open_baseSet.mem_nhds hx'] with y hy hy'
  rw [inCoordinates_eq hy' hy',
    ← e.comp_continuousLinearEquivAt_eq_coord_change e' ⟨hy,hy'⟩,
    ← e'.comp_continuousLinearEquivAt_eq_coord_change e ⟨hy',hy⟩]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, Trivialization.coe_continuousLinearEquivAt_eq,
    Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.symmL_continuousLinearMapAt,
    Trivialization.continuousLinearMapAt_symmL, hy]
  rfl

/-- Local smooth matrices in an atlas suffice to construct a single
smooth twisting diffeomorphism of the bundle. -/
def bundleDiffeomorph_of_local_matrices
    (charts : ∀ x, ∃ (e : Trivialization F (TotalSpace.proj : TotalSpace F E → X))
      (_ : MemTrivializationAtlas e), x ∈ e.baseSet ∧
      ContMDiffAt IX IL n (fun y => (e.continuousLinearMapAt ℝ y).comp ((A y).comp (e.symmL ℝ y))) x ∧
      ContMDiffAt IX IL n (fun y => (e.continuousLinearMapAt ℝ y).comp ((B y).comp (e.symmL ℝ y))) x)
    (sqA : ∀ x v, A x (A x v) = -v) (sqB : ∀ x v, B x (B x v) = -v)
    (anti : ∀ x v, B x (A x v) = -(A x (B x v))) :
    Diffeomorph IE IE (TotalSpace F E) (TotalSpace F E) n := by
  have h (x : X) :
      ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (A y)) x ∧
        ContMDiffAt IX IL n (fun y => inCoordinates F E F E x y x y (B y)) x := by
    obtain ⟨e,he,hx,ha,hb⟩ := charts x
    exact ⟨contMDiffInCoordinates_of_trivialization A x e hx ha,
      contMDiffInCoordinates_of_trivialization B x e hx hb⟩
  exact bundleDiffeomorph A B (fun x => (h x).1) (fun x => (h x).2) sqA sqB anti

end LocalMatrices

end NonlinearHodge.PaperGeometry.HitchinTwist

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {E B X S V Y F : Type*} {U : X → Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] {f : X → S}
  [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]

local notation "IX" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V)

/-- A smooth bundle realizing the vertical tangent carries the same twist
as the marked reconstruction, through the given fiber identification. -/
theorem bundleDiffeomorph_eq_markedVerticalTwist
    (JA JB : ∀ x, U x →L[ℝ] U x)
    (hA : ∀ x, ContMDiffAt IX 𝓘(ℝ,F →L[ℝ] F) ∞ (fun y => inCoordinates F U F U x y x y (JA y)) x)
    (hB : ∀ x, ContMDiffAt IX 𝓘(ℝ,F →L[ℝ] F) ∞ (fun y => inCoordinates F U F U x y x y (JB y)) x)
    (sqA : ∀ x v, JA x (JA x v) = -v) (sqB : ∀ x v, JB x (JB x v) = -v)
    (anti : ∀ x v, JB x (JA x v) = -(JA x (JB x v)))
    (mark : Diffeomorph IX IP X (S × Y) ω) (over : ∀ z, (mark z).1 = f z)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) (A : V →ₗ[ℝ] V)
    (fiber : TangentSequence.Vertical (E := E) (B := B) f x ≃ₗ[ℝ] U x)
    (markedA : transportEnd fiber (JA x).toLinearMap = markedVerticalComplexStructure mark over x hf A)
    (markedB : transportEnd fiber (JB x).toLinearMap = Complex.I • LinearMap.id)
    (v : TangentSequence.Vertical (E := E) (B := B) f x) :
    HitchinTwist.bundleDiffeomorph JA JB hA hB sqA sqB anti (TotalSpace.mk' F x (fiber v)) =
      TotalSpace.mk' F x (fiber (markedVerticalTwist mark over x hf A v)) := by
  rw [(HitchinTwist.bundleDiffeomorph_fiber JA JB hA hB sqA sqB anti x).1 (fiber v)]
  apply congrArg (TotalSpace.mk' F x)
  change HitchinTwist.twist (JA x).toLinearMap (JB x).toLinearMap (fiber v) =
    fiber (markedVerticalTwist mark over x hf A v)
  rw [← twist_transport fiber (JA x).toLinearMap (JB x).toLinearMap,markedA,markedB,markedVerticalTwist]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy

