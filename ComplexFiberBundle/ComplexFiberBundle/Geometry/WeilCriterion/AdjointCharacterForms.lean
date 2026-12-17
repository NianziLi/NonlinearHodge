import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCharacteristic
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilRemak

/-! Passing from the principal affine change of connection coefficients to
the adjoint and character coefficients, and recovering the original forms
using a linear equivariant left inverse of the joint differential. -/
noncomputable section
open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil
open Remak FlatCharts FlatCharts.PrincipalGeometry

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

local notation "IC" => 𝓘(ℂ, ℂ)
local notation "IG(" G ")" => 𝓘(ℂ, ComplexManifold.model G)
local notation "EndG(" G ")" => (ComplexManifold.model G →L[ℂ] ComplexManifold.model G)
local notation "IE(" G ")" => 𝓘(ℂ, EndG(G))

abbrev adjointDifferential (G : ComplexManifold) [Group G.carrier] :
    G.model →L[ℂ] EndG(G) :=
  mfderiv IG(G) IE(G) (adjointTangent G) 1

section Combine
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] {r : ℕ}

/-- Apply the fixed retraction after evaluating all coefficients in
the same tangent direction. -/
private def combineLinear (R : E × (Fin r → ℂ) →ₗ[ℂ] P) :
    ((ℂ →L[ℂ] E) × (Fin r → ℂ →L[ℂ] ℂ)) →ₗ[ℂ] (ℂ →L[ℂ] P) where
  toFun h := R.toContinuousLinearMap.comp (h.1.prod (ContinuousLinearMap.pi h.2))
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    change R (a.1 v + b.1 v,fun j => a.2 j v + b.2 j v) =
      R (a.1 v,fun j => a.2 j v) + R (b.1 v,fun j => b.2 j v)
    exact map_add R (a.1 v,fun j => a.2 j v) (b.1 v,fun j => b.2 j v)
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro v
    change R (c • a.1 v,fun j => c • a.2 j v) = c • R (a.1 v,fun j => a.2 j v)
    exact map_smul R c (a.1 v,fun j => a.2 j v)

end Combine

local instance scalarCharacter {Γ : Type} [Group Γ] : Module (MonoidAlgebra ℂ Γ) ℂ :=
  characterCoefficientModule
local instance scalarTowerForForms {Γ : Type} [Group Γ] : IsScalarTower ℂ (MonoidAlgebra ℂ Γ) ℂ := characterCoefficientTower

variable {G B Total : ComplexManifold} [Group G.carrier] [ChartedSpace ℂ B.carrier]
    {ι P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
    {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
    {J : ι → ι → B.carrier → ℂ →L[ℂ] ℂ} {shift : ι → ι → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G)
    (frames : bundle.FormCoordinates O g J shift) (e : CurveFrames O J)
    (gHol : ∀ i j, MDifferentiableOn IC IG(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames e)
    (ρ : G.carrier →* EndG(G)) (hρ : ∀ h, ρ h = adjointTangent G h)
    (hol : MDifferentiable IG(G) IE(G) ρ)
    (adj : Remak.Bundle O G.model)
    (hadj : ∀ i j s, s ∈ O i → s ∈ O j → adj.T i j s = adjointTangent G (g i j s))

include hρ in
private theorem adjoint_inverse (h : G.carrier) (w : G.model) :
    adjointTangent G h⁻¹ (adjointTangent G h w) = w := by
  rw [←hρ,←hρ]
  change (ρ h⁻¹ * ρ h) w = w
  rw [←map_mul,inv_mul_cancel,map_one]
  rfl

omit [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P] in
include gHol law hρ hol hadj in
private theorem adjoint_shift (i j : ι) (s : B.carrier) (hi : s ∈ O i) (hj : s ∈ O j)
    (v : ℂ) (w : G.model) :
    adjointDifferential G (frames.lieFrame (shift i j s v)) (adj.T i j s w) =
      e.D i (adj.T i j) s v w := by
  have hn : (O i ∩ O j : Set B.carrier) ∈ 𝓝 s :=
    ((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩
  have ht := (gHol i j).mdifferentiableAt hn
  have hr := bundle.rightMultiplication_holomorphic (g i j s)⁻¹ (g i j s)
  have eq : adj.T i j =ᶠ[𝓝 s] ρ ∘ g i j := by
    filter_upwards [hn] with y hy
    exact (hadj i j y hy.1 hy.2).trans (hρ _).symm
  have heq : adjointTangent G = ⇑ρ := funext fun h => (hρ h).symm
  unfold adjointDifferential
  erw [heq,law i j s hi hj v, mfderiv_comp s hr ht,
      e.D_eq_mfderiv hi ((adj.hol i j).mdifferentiableAt hn)]
  exact representation_logarithmic ρ (hol 1) ht hr eq _ w

include gHol law hρ hol hadj in
/-- Under an equivariant retraction, the matrix and scalar connection
equations together are equivalent to the original principal equation. -/
theorem forms_iff_adjoint_characters
    (dequiv : ∀ (h : G.carrier) (v : G.model),
      adjointDifferential G (adjointTangent G h v) =
        ((adjointTangent G h).comp (adjointDifferential G v)).comp (adjointTangent G h⁻¹))
    {r : ℕ} (dχ : Fin r → (P →ₗ[MonoidAlgebra ℂ G.carrier] ℂ))
    (R : EndG(G) × (Fin r → ℂ) →ₗ[ℂ] P)
    (left : ∀ v, R (adjointDifferential G (frames.lieFrame v),fun l => dχ l v) = v)
    (equiv : ∀ (h : G.carrier) (b : EndG(G)) (v : Fin r → ℂ),
      R (((adjointTangent G h).comp b).comp (adjointTangent G h⁻¹),v) =
        MonoidAlgebra.of ℂ G.carrier h • R (b,v)) :
    Nonempty (ConnectionForms O g J shift) ↔ Nonempty (Remak.Forms e adj) ∧
      ∀ l, Nonempty (ConnectionForms O g J (fun i j s v => dχ l (shift i j s v))) := by
  have : FiniteDimensional ℂ P := frames.lieFrame.symm.toLinearEquiv.finiteDimensional
  have hlog := adjoint_shift bundle frames e gHol law ρ hρ hol adj hadj
  have inv := adjoint_inverse ρ hρ
  constructor
  · rintro ⟨a⟩
    let D := (adjointDifferential G).comp frames.lieFrame.toContinuousLinearMap
    refine ⟨⟨fun i s => D.comp (a.coeff i s),?_,?_⟩,fun l => ⟨a.map (dχ l)⟩⟩
    · intro i s hs
      exact MDifferentiableWithinAt.clm_comp (g := fun _ => D)
        mdifferentiableWithinAt_const (a.hol i s hs)
    · intro i j s hi hj v w
      change adjointDifferential G (frames.lieFrame (a.coeff j s (J i j s v))) (adj.T i j s w) =
        adj.T i j s (adjointDifferential G (frames.lieFrame (a.coeff i s v)) w) + e.D i (adj.T i j) s v w
      rw [a.overlap i j s hi hj v,map_add,map_add,add_apply,
        hlog i j s hi hj v w,frames.adjoint,dequiv,hadj i j s hi hj,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,inv]
  · rintro ⟨⟨a⟩,b⟩
    let d := fun l => (b l).some
    let U := (combineLinear R).toContinuousLinearMap
    refine ⟨fun i s => U (a.coeff i s,fun l => (d l).coeff i s),?_,?_⟩
    · intro i s hs
      have h : MDifferentiableWithinAt IC 𝓘(ℂ, Fin r → ℂ →L[ℂ] ℂ)
          (fun y l => (d l).coeff i y) (O i) s :=
        mdifferentiableWithinAt_pi_space.mpr fun l => (d l).hol i s hs
      exact U.differentiable.comp_mdifferentiableWithinAt ((a.hol i s hs).prodMk_space h)
    · intro i j s hi hj v
      let h := g i j s
      let z := shift i j s v
      have hA : a.coeff j s (J i j s v) =
          ((adjointTangent G h).comp (a.coeff i s v)).comp (adjointTangent G h⁻¹) +
            adjointDifferential G (frames.lieFrame z) := by
        apply ContinuousLinearMap.ext
        intro w
        have hh := a.overlap i j s hi hj v (adjointTangent G h⁻¹ w)
        rw [← hlog i j s hi hj,hadj i j s hi hj] at hh
        have hid : adjointTangent G (g i j s) (adjointTangent G h⁻¹ w) = w := by
          simpa only [inv_inv] using inv h⁻¹ w
        rw [hid] at hh
        exact hh
      have hB : (fun l => (d l).coeff j s (J i j s v)) =
          (fun l => (d l).coeff i s v) + (fun l => dχ l z) := by
        funext l
        have hh := (d l).overlap i j s hi hj v
        rw [characterCoefficient_of] at hh
        exact hh
      change R (a.coeff j s (J i j s v),fun l => (d l).coeff j s (J i j s v)) =
        MonoidAlgebra.of ℂ G.carrier h • R (a.coeff i s v,fun l => (d l).coeff i s v) + z
      rw [hA,hB]
      exact (map_add R
        (((adjointTangent G h).comp (a.coeff i s v)).comp (adjointTangent G h⁻¹),
          fun l => (d l).coeff i s v)
        (adjointDifferential G (frames.lieFrame z),fun l => dχ l z)).trans
        (congrArg₂ (· + ·) (equiv h _ _) (left z))

end NonlinearHodge.PaperGeometry.Weil
end
