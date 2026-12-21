import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixExponential
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GroupHolPair

/-!
# The exponential frame of a matrix principal bundle

The inverse identity chart on the actual matrix group is its exponential.
Consequently the section, pullback connection and linearized Higgs formulas
need no chart or one-parameter hypothesis. The bracket in these formulas
is the commutator in the algebra of matrix and inverse-matrix slots.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.ClassicalBundles.Principal NonlinearBKNMorphism.Linearization
open Set Filter VectorField
open scoped Manifold Topology ContDiff

variable (G : ReductiveGroup)
local notation "E" => Slot G.n → ℂ

theorem lieCharts : LieGroupCharts G.manifold :=
  ⟨holPair_of_joint G.matrixMul_holomorphic,G.matrixInv_holomorphic⟩

theorem identity_exp (z : G.Lie) : (identityPatch G.manifold).back z = G.matrixExp z := by
  change (G.matrixChart 1).symm (z + G.matrixChart 1 1) = _
  rw [matrixChart_self,add_zero,matrixChart_back,one_mul]

theorem radial (a : G.manifold.model) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ r : ℂ in 𝓝 0,
      (identityPatch G.manifold).back (r • a) * (identityPatch G.manifold).back (t • a) =
      (identityPatch G.manifold).back ((r + t) • a) := by
  refine Eventually.of_forall fun t => Eventually.of_forall fun r => ?_
  exact (congrArg₂ (fun x y : G.MatrixCarrier => x * y) (G.identity_exp (r • a))
    (G.identity_exp (t • a))).trans
      ((G.matrixExp_line a r t).trans (G.identity_exp ((r+t) • a)).symm)

def expFrame : ExpChart G.Lie := ofGroup G.lieCharts G.radial

def ambientExp (a : G.Lie) : E := G.embed (G.matrixExp a)

theorem ambientExp_diff : Differentiable ℂ G.ambientExp := G.param_diff 1

theorem ambientExp_deriv : HasFDerivAt G.ambientExp G.Lie.subtypeL 0 := by
  have he : G.ambientExp = G.ambientLaw.exponential := funext (G.embed_exp)
  rw [he]
  exact G.ambientLaw.exp_deriv.hasFDerivAt

theorem ambientExp_zero : G.ambientExp 0 = G.coord 1 := by
  rw [ambientExp,matrixExp_zero]
  rfl

theorem exp_product : ∀ᶠ p : G.Lie × G.Lie in 𝓝 (0,0),
    G.ambientExp (G.expFrame.mul p) = G.ambientMul (G.ambientExp p.1) (G.ambientExp p.2) := by
  let m := fun p : G.Lie × G.Lie => G.matrixExp p.1 * G.matrixExp p.2
  have hc : Continuous m :=
    (G.matrixExp_continuous.comp continuous_fst).mul (G.matrixExp_continuous.comp continuous_snd)
  have h₀ : m (0,0) ∈ (G.matrixChart 1).source := by
    simp only [m,matrixExp_zero,one_mul]
    exact G.matrixChart_mem _
  filter_upwards [hc.continuousAt.eventually
    ((G.matrixChart 1).open_source.eventually_mem h₀)] with p hp
  let i := identityPatch G.manifold
  have hx : i.back (i.read (m p)) = m p := i.back_read hp
  have e : i.back p.1 * i.back p.2 = m p :=
    congrArg₂ (fun x y : G.MatrixCarrier => x * y) (G.identity_exp p.1) (G.identity_exp p.2)
  have hm : G.matrixExp (G.expFrame.mul p) = m p :=
    (G.identity_exp (G.expFrame.mul p)).symm.trans
      ((congrArg (fun z => i.back (i.read z)) e).trans hx)
  exact (congrArg G.embed hm).trans (G.embed_mul _ _)

theorem invariant_related (a : G.Lie) :
    (fun z => fderiv ℂ G.ambientExp z (invariant G.expFrame a z)) =ᶠ[𝓝 0]
      (G.ambientMul a.val) ∘ G.ambientExp := by
  let m := G.expFrame.mul
  have hm : ∀ᶠ p in 𝓝 ((0 : G.Lie),(0 : G.Lie)), ContDiffAt ℂ 2 m p :=
    G.expFrame.smooth.eventually (by simp)
  have hc : ContinuousAt (fun z : G.Lie => ((0 : G.Lie),z)) 0 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually hm,hc.eventually (eventually_eventually_nhds.mpr G.exp_product),
    G.expFrame.left] with z hz he h₀
  have he' : (fun t => G.ambientExp (m (t,z))) =ᶠ[𝓝 0]
      (G.ambientMul.flip (G.ambientExp z)) ∘ G.ambientExp :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually he
  have hi : HasFDerivAt (fun t : G.Lie => (t,z)) (ContinuousLinearMap.inl ℂ G.Lie G.Lie) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have dl := (G.ambientExp_diff _).hasFDerivAt.comp 0
    ((hz.differentiableAt (by decide)).hasFDerivAt.comp 0 hi)
  have dr := (G.ambientMul.flip (G.ambientExp z)).hasFDerivAt.comp 0 G.ambientExp_deriv
  have eq := DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq he')) a
  change fderiv ℂ G.ambientExp (G.expFrame.mul (0,z)) (invariant G.expFrame a z) =
      G.ambientMul a.val (G.ambientExp z) at eq
  rw [h₀] at eq
  exact eq

theorem bracket_commutator (a b : G.Lie) :
    (bracket G.expFrame a b).val = G.ambientMul a.val b.val - G.ambientMul b.val a.val := by
  have hd : ContDiffAt ℂ 2 G.ambientExp 0 :=
    (MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
      G.ambientExp_diff.differentiableOn 0 (mem_univ _)).contDiffAt
  have he := SemisimpleEnergy.lieBracket_related 0 hd
    (invariant_smooth G.expFrame a) (invariant_smooth G.expFrame b)
    (G.ambientMul a.val).differentiableAt (G.ambientMul b.val).differentiableAt
    (G.invariant_related a) (G.invariant_related b)
  have hneg : lieBracket ℂ (invariant G.expFrame a) (invariant G.expFrame b) 0 =
      -bracket G.expFrame a b := actionBracket_eq_neg_left G.expFrame.mul
        G.expFrame.smooth G.expFrame.left G.expFrame.right a b
  rw [hneg,G.ambientExp_deriv.fderiv,map_neg,G.ambientExp_zero,
    lieBracket_eq] at he
  dsimp only at he
  rw [(G.ambientMul a.val).fderiv,(G.ambientMul b.val).fderiv,
    ambientMul_one,ambientMul_one,← neg_sub] at he
  exact neg_inj.mp he

/-- Matrix coordinates on the tangent space, including the inverse block. -/
def slots : G.manifold.model →L[ℂ] (Slot G.n → ℂ) := G.Lie.subtypeL

theorem slots_bracket (a b : G.manifold.model) :
    G.slots (bracket (ofGroup G.lieCharts G.radial) a b) =
      G.ambientMul (G.slots a) (G.slots b) - G.ambientMul (G.slots b) (G.slots a) :=
  G.bracket_commutator a b

section Bundle

variable {S : ComplexManifold.{0}} {P V : Type}
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.manifold.model] [IsScalarTower ℝ ℂ G.manifold.model]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace V P]
    (D : Principal S G.manifold P V) (A : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

/-- Lemma 2.36 in the actual section frame. -/
theorem matrix_pullback (p : Bool) (v : S.model) (W : S.model → G.manifold.model) :
    let B := formCoefficient D A s i p v
    G.slots (pullbackD p 0 (fun y => inducedCoefficient D A s i p v y.2)
      (fun _ => 0) v W 0) =
      G.slots (delta p W 0 v) + (2 : ℂ)⁻¹ •
        (G.ambientMul (G.slots B) (G.slots (W 0)) -
          G.ambientMul (G.slots (W 0)) (G.slots B)) := by
  dsimp only
  rw [inducedPullback D A s i G.lieCharts G.radial,map_add,map_smul,slots_bracket]

/-- Lemma 2.37 with the commutator convention fixed by the matrix group. -/
theorem matrix_linearHiggs (a b : G.manifold.model) :
    G.slots (linearHiggs 0 (fun y : S.model × G.manifold.model => translatedField D s i a y.2)
      (fun _ => 0) 0 b) = (2 : ℂ)⁻¹ •
        (G.ambientMul (G.slots a) (G.slots b) - G.ambientMul (G.slots b) (G.slots a)) := by
  rw [translatedLinearHiggs D s i G.lieCharts G.radial,map_smul,slots_bracket]

end Bundle

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
