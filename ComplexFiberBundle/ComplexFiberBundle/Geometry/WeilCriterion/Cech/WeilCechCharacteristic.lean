import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLiftedLogs
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilSurfaceTrace
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilDiscConnections

/-! # Evaluating the principal lifting obstruction on the surface cycle -/

noncomputable section

open TopologicalSpace Topology ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

local notation "IC" => 𝓘(ℂ, ℂ)

namespace LiftedTransitions

variable {S ι G L : Type} [TopologicalSpace S] [Fintype ι] [Group G] [TopologicalSpace G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [SimplyConnectedSpace L]
  {p : L →* G} {O : ι → Opens S} {g : ι → ι → S → G}
  (A : LiftedTransitions p O g) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (D : SurfaceTrace O)

/-- The fundamental group is abelian via the central deck kernel. -/
def commFundamental (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p) :
    CommGroup (FundamentalGroup G (1 : G)) where
  __ := (inferInstance : Group (FundamentalGroup G (1 : G)))
  mul_comm a b := by
    let e := fundamentalGroupEquivCoverKernel p cover onto
    apply e.injective
    rw [map_mul, map_mul]
    exact Subtype.ext (Subgroup.mem_center_iff.mp
      (covering_kernel_le_center p cover (e b).property) (e a).val)

/-- Evaluate the principal obstruction on the chosen integral cycle.
The cycle need not be primitive for the torsion test. -/
def cechCharacteristic : FundamentalGroup G (1 : G) := by
  letI := commFundamental p cover onto
  exact Additive.toMul (∑ t : Triple O, D.weight t • Additive.ofMul
    (A.obstruction cover onto t.i t.j t.k t.point))

variable [LocallyPathConnectedSpace G] [ChartedSpace ℂ S]
  (χ : G →ₜ* ℂˣ)
  (hol : ∀ i j, MDifferentiableOn IC IC (fun s => (χ (g i j s) : ℂ)) (O i ∩ O j))

/-- Character degree formula in the same Čech model on both sides. -/
theorem degree_eq_characterWinding :
    D.degree (A.characterLogs cover χ hol).chernOnTriple =
      characterWindingHom p cover onto χ (Additive.ofMul (A.cechCharacteristic cover onto D)) := by
  letI := commFundamental p cover onto
  change (∑ t : Triple O, D.weight t * (A.characterLogs cover χ hol).chernOnTriple t) =
    characterWindingHom p cover onto χ (∑ t : Triple O, D.weight t • Additive.ofMul
      (A.obstruction cover onto t.i t.j t.k t.point))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_zsmul, zsmul_eq_mul]
  exact congrArg (D.weight t * ·) (A.chernCocycle_eq_characterWinding cover onto χ hol
    t.i t.j t.k t.point t.mem.1 t.mem.2.1 t.mem.2.2)

end LiftedTransitions

open Remak FlatCharts

attribute [local instance] characterCoefficientModule characterCoefficientTower

variable {G B Total : ComplexManifold} [Group G.carrier]
  [ChartedSpace ℂ B.carrier] {ι P : Type}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [Module (MonoidAlgebra ℂ G.carrier) P]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G.carrier) P]
  {O : ι → Opens B.carrier} {g : ι → ι → B.carrier → G.carrier}
  {J : ι → ι → B.carrier → ℂ →L[ℂ] ℂ} {shift : ι → ι → B.carrier → ℂ → P}
  (bundle : PrincipalGeometry Total B G)
  (frames : bundle.FormCoordinates O g J shift) (e : CurveFrames O J)

local notation "IG" => 𝓘(ℂ, ComplexManifold.model G)

/-- On every overlap the affine shift is the derivative of the
transition normalized by right translation to the identity. -/
def CurveShiftLaw : Prop :=
  ∀ i j s, s ∈ O i → s ∈ O j → ∀ v,
    frames.lieFrame (shift i j s v) =
      mfderiv IC IG (fun x => g i j x * (g i j s)⁻¹) s
        (mfderiv IC IC (e.chart i).symm (e.chart i s) v)

theorem characterTransition_hol
    (gHol : ∀ i j, MDifferentiableOn IC IG (g i j) (O i ∩ O j))
    (χ : G.carrier →ₜ* ℂˣ) (hol : MDifferentiable IG IC (fun x => (χ x : ℂ)))
    (i j : ι) :
    MDifferentiableOn IC IC (fun s => (χ (g i j s) : ℂ)) (O i ∩ O j) :=
  by
    intro s hs
    exact ((hol (g i j s)).comp s ((gHol i j).mdifferentiableAt
      (((O i).isOpen.inter (O j).isOpen).mem_nhds hs))).mdifferentiableWithinAt

theorem character_isLogShift
    (gHol : ∀ i j, MDifferentiableOn IC IG (g i j) (O i ∩ O j))
    (χ : G.carrier →ₜ* ℂˣ) (hol : MDifferentiable IG IC (fun x => (χ x : ℂ)))
    (law : CurveShiftLaw bundle frames e)
    (A : LineTransitionLogs (E := ℂ) O)
    (trans : ∀ i j s, A.transition i j s = χ (g i j s)) :
    A.IsLogShift e (fun i j s v =>
      characterDifferentialInForms bundle frames χ.toMonoidHom hol (shift i j s v)) := by
  intro i j s hi hj v
  have hn := ((O i).isOpen.inter (O j).isOpen).mem_nhds (show s ∈ (O i ∩ O j : Set B.carrier)
    from ⟨hi,hj⟩)
  erw [e.D_eq_mfderiv hi ((A.holomorphic i j).mdifferentiableAt hn), A.mfderiv_log_eq i j hi hj]
  let f := fun x => (χ x : ℂ)
  let r := fun x => g i j x * (g i j s)⁻¹
  let T := (A.transition i j s : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have hr : MDifferentiableAt IC IG r s :=
    (bundle.rightMultiplication_holomorphic _ _).comp s ((gHol i j).mdifferentiableAt hn)
  have heq : f ∘ r = T ∘ (fun x => (A.transition i j x : ℂ)) := by
    funext x
    simp [f, r, T, trans, mul_comm]
  have hline : MDifferentiableAt IC IC (fun x => (A.transition i j x : ℂ)) s := by
    simp only [trans]
    exact (hol _).comp s ((gHol i j).mdifferentiableAt hn)
  let u : ℂ := mfderiv IC IC (e.chart i).symm (e.chart i s) v
  have h := congrArg (fun w : B.carrier → ℂ => (by exact mfderiv IC IC w s u : ℂ)) heq
  have hh : MDifferentiableAt IG IC f (r s) := hol _
  rw [mfderiv_comp s hh hr, show r s = 1 from mul_inv_cancel _,
    mfderiv_comp s T.differentiableAt.mdifferentiableAt hline, mfderiv_eq_fderiv, T.fderiv] at h
  change characterDifferential χ.toMonoidHom (frames.lieFrame (shift i j s v)) = _
  rw [law i j s hi hj v]
  exact h

end NonlinearHodge.PaperGeometry.Weil
