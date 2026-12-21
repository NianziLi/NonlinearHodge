import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionLie
import NonlinearBKNMorphism.Geometry.Coupling.AssociatedCurvature
import NonlinearBKNMorphism.Geometry.Correspondence.ParameterHolomorphic

/-!
# Complex infinitesimal actions in holomorphic fiber charts

A holomorphic inverse orbit yields complex linear dependence on the
Lie algebra. Holomorphicity of each group element makes each coefficient
holomorphic in the fiber coordinate. The homomorphism law follows by
transporting the bracket of the fundamental fields and comparing the
real and complex derivatives of their chart components.
-/

noncomputable section
open Filter VectorField NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.Coupling.Associated.FiberFrame

variable {G D Y V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D G]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [ChartedSpace V Y] [MulAction G Y]
    [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [ContMDiffSMul 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ G Y]
    [IsManifold 𝓘(ℂ,V) 1 Y]

local notation "JV" => 𝓘(ℝ,V)
local notation "CV" => 𝓘(ℂ,V)
local notation "CD" => 𝓘(ℂ,D)


section Linearity

variable [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]

omit [IsManifold JV ∞ Y] [IsManifold CV 1 Y] in
theorem chartField_smul (e : OpenPartialHomeomorph Y V)
    (horb : ∀ y : Y, MDifferentiable CD CV (fun g : G => g⁻¹ • y))
    (ce : ContMDiffOn JV JV ∞ e e.source)
    (he : MDifferentiableOn CV CV e e.source)
    (z : V) (hz : z ∈ e.target) (c : ℂ) (a : D) :
    chartField G D e z (c • a) = c • chartField G D e z a := by
  have h₁ : fundamental G D V (e.symm z) (Complex.I • a) =
      Complex.I • fundamental G D V (e.symm z) a :=
    (Graphs.Suspension.complex_iff (1 : G)
      ((smooth_inverse_orbit (K := G) (L := D) (E := V) (e.symm z)).mdifferentiable
        (by simp) 1)).mp (horb _ 1) a
  have hs := e.open_source.mem_nhds (e.map_target hz)
  have h₂ := (Graphs.Suspension.complex_iff (e.symm z)
    ((ce.contMDiffAt hs).mdifferentiableAt (by simp))).mp (he.mdifferentiableAt hs)
  have h₃ : chartField G D e z (Complex.I • a) = Complex.I • chartField G D e z a := by
    unfold chartField
    rw [ContinuousLinearMap.comp_apply, h₁]
    exact h₂ _
  rw [complex_smul_split c a,complex_smul_split c (chartField G D e z a),
    map_add,map_smul,map_smul,h₃]

end Linearity


variable (e : OpenPartialHomeomorph Y V)
    (hact : ∀ k : G, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,V) (fun y : Y => k • y))
    (ce : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e e.source)
    (he : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,V) e e.source)
    (hi : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,V) e.symm e.target)

include hact ce he hi

theorem chartField_holomorphic (z : V) (hz : z ∈ e.target) (a : D) :
    DifferentiableAt ℂ (fun t => chartField G D e t a) z := by
  have hs := e.open_source.mem_nhds (e.map_target hz)
  have hg : ∀ᶠ y in 𝓝 (e.symm z), MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) e y := by
    filter_upwards [hs] with y hy
    exact he.mdifferentiableAt (e.open_source.mem_nhds hy)
  have h := fundamental_holomorphic (K := G) (E := V) (L := D) (V := V) (g := ⇑e)
    (y := e.symm z) hact (ce.contMDiffAt hs) hg a
  exact (h.comp z (hi.mdifferentiableAt (e.open_target.mem_nhds hz))).differentiableAt

private theorem chartField_section (z : V) (hz : z ∈ e.target) (a : D) :
    MDifferentiableAt JV (JV).tangent
      (fun t => (⟨t,chartField G D e t a⟩ : TangentBundle JV V)) z := by
  rw [mdifferentiableAt_totalSpace]
  refine ⟨mdifferentiableAt_id,?_⟩
  have hd := (chartField_holomorphic e hact ce he hi z hz a).restrictScalars ℝ
  simpa only [trivializationAt_model_space_apply] using! hd.mdifferentiableAt


theorem chartField_bracket (z : V) (hz : z ∈ e.target) (a b : D) :
    fderiv ℂ (fun t => chartField G D e t b) z (chartField G D e z a) -
      fderiv ℂ (fun t => chartField G D e t a) z (chartField G D e z b) =
    chartField G D e z (commutator G a b) := by
  let X : D → V → V := fun v t => chartField G D e t v
  have hy := e.map_target hz
  have rel (v : D) : ∀ᶠ y in 𝓝 (e.symm z),
      mfderiv JV JV e y (fundamental G D V y v) = X v (e y) := by
    filter_upwards [e.open_source.mem_nhds hy] with y h
    exact congrArg (fun t => (show V from mfderiv JV JV e t (fundamental G D V t v)))
      (e.left_inv h).symm
  have ht := mlieBracket_related (f := ⇑e) (x := e.symm z)
    («V» := fun y => fundamental G D V y a) (W := fun y => fundamental G D V y b)
    (V' := fun t => X a t) (W' := fun t => X b t)
    (ce.contMDiffAt (e.open_source.mem_nhds hy))
    ((smooth_fundamental (K := G) (Y := Y) (E := V) a _).mdifferentiableAt (by simp))
    ((smooth_fundamental (K := G) (Y := Y) (E := V) b _).mdifferentiableAt (by simp))
    (chartField_section e hact ce he hi _ (e.map_source hy) a)
    (chartField_section e hact ce he hi _ (e.map_source hy) b)
    (rel a) (rel b)
  rw [mlieBracket_fundamental] at ht
  have hb : lieBracket ℝ (X a) (X b) (e (e.symm z)) =
      chartField G D e z (commutator G a b) := by
    have h := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := V)
      (V := fun t => X a t) (W := fun t => X b t) (s := Set.univ)
    rw [lieBracketWithin_univ] at h
    exact (congrFun h (e (e.symm z))).symm.trans ht.symm
  rw [e.right_inv hz, lieBracket,
    ((chartField_holomorphic e hact ce he hi z hz b).hasFDerivAt.restrictScalars ℝ).fderiv,
    ((chartField_holomorphic e hact ce he hi z hz a).hasFDerivAt.restrictScalars ℝ).fderiv] at hb
  exact hb

end NonlinearBKNMorphism.Coupling.Associated.FiberFrame
