import NonlinearBKNMorphism.Geometry.Subfibrations.StabilizerLie
import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental

/-!
# Complex stabilizer criterion for associated submanifolds

Use the actual stabilizer of the image of a closed holomorphic
embedding. All tangent maps and the infinitesimal action in the
statement use complex differentiation, including the differential
of the stabilizer inclusion.
-/

noncomputable section
open Set
open scoped Manifold ContDiff Pointwise
open NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Subfibrations

variable {G X Y L E A F : Type*}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L] [FiniteDimensional ℂ L]
    [ChartedSpace L G] [LieGroup 𝓘(ℂ,L) ∞ G]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
    [TopologicalSpace Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    [ChartedSpace A Y] [IsManifold 𝓘(ℂ,A) 1 Y]
    [MulAction G X]

local notation "CL" => 𝓘(ℂ,L)
local notation "CE" => 𝓘(ℂ,E)
local notation "CA" => 𝓘(ℂ,A)
local notation "RL" => 𝓘(ℝ,L)
local notation "RE" => 𝓘(ℝ,E)
local notation "RA" => 𝓘(ℝ,A)


/-- The holomorphic infinitesimal action in the inverse-orbit convention. -/
def inverseGenerator (G L E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace L G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] [MulAction G X]
    (a : L) (x : X) : E :=
  mfderiv 𝓘(ℂ,L) 𝓘(ℂ,E) (fun g : G => g⁻¹ • x) 1 a

theorem smooth_action_of_holomorphic
    (ha : MDifferentiable (ModelWithCorners.prod CL CE) CE
      (fun p : G × X => p.1 • p.2)) : ContMDiffSMul RL RE ∞ G X := by
  let _ : ChartedSpace (L × E) (G × X) := prodChartedSpace L G E X
  refine ⟨?_⟩
  rw [← modelWithCornersSelf_prod] at ha ⊢
  let _ : IsManifold 𝓘(ℂ,L × E) 1 (G × X) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G X
  exact smooth_of_complex (holomorphic_smooth ha)

theorem real_inverseGenerator
    (ha : MDifferentiable (ModelWithCorners.prod CL CE) CE
      (fun p : G × X => p.1 • p.2)) (x : X) (a : L) :
    fundamental G L E x a = inverseGenerator G L E a x := by
  let _ := ActionFlow.realLie (L := L) (G := G)
  let _ := smooth_action_of_holomorphic ha
  have hc : MDifferentiable CL CE (fun g : G => g⁻¹ • x) :=
    ha.comp (((contMDiff_inv (I := CL) (G := G) (n := ∞)).mdifferentiable
      (by simp)).prodMk mdifferentiable_const)
  exact real_mfderiv_complex (hc 1)
    ((smooth_inverse_orbit (K := G) (L := L) (E := E) x).mdifferentiable (by simp) 1) a


variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {i : Y → X} [ChartedSpace F (MulAction.stabilizer G (range i))]
  [LieGroup 𝓘(ℂ,F) ∞ (MulAction.stabilizer G (range i))]

local notation "CF" => 𝓘(ℂ,F)
local notation "RF" => 𝓘(ℝ,F)
local notation "Stab" => MulAction.stabilizer G (range i)
local notation "incl" => Subgroup.subtype (MulAction.stabilizer G (range i))

/-- Tangency iff membership in the Lie algebra of the actual stabilizer. -/
theorem complex_stabilizer_tangent_iff
    (ha : MDifferentiable (ModelWithCorners.prod CL CE) CE
      (fun p : G × X => p.1 • p.2))
    (hi : MDifferentiable CA CE i)
    (hdi : ∀ y, Function.Injective (mfderiv CA CE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : MDifferentiable CF CL incl)
    (a : L) :
    (∃ b : F, mfderiv CF CL incl 1 b = a) ↔
      ∀ y, ∃ v, mfderiv CA CE i y v = inverseGenerator G L E a (i y) := by
  let _ := FiniteDimensional.trans ℝ ℂ E
  let _ := FiniteDimensional.trans ℝ ℂ A
  let _ := FiniteDimensional.trans ℝ ℂ F
  let _ := complexAtlasSmooth E X
  let _ := complexAtlasSmooth A Y
  let _ := realAtlasOfComplex E X
  let _ := realAtlasOfComplex A Y
  let _ := ActionFlow.realLie (L := F) (G := Stab)
  let _ := ActionFlow.realLie (L := L) (G := G)
  let _ := smooth_action_of_holomorphic ha
  have hi' := smooth_of_complex (holomorphic_smooth hi)
  have hj' := smooth_of_complex (holomorphic_smooth hj)
  have di (y : Y) (v : A) : mfderiv RA RE i y v = mfderiv CA CE i y v :=
    real_mfderiv_complex (hi y) (hi'.mdifferentiable (by simp) y) v
  have dj (b : F) : mfderiv RF RL incl 1 b = mfderiv CF CL incl 1 b :=
    real_mfderiv_complex (hj 1) (hj'.mdifferentiable (by simp) 1) b
  have hid (y : Y) : Function.Injective (mfderiv RA RE i y) :=
    fun u v h => hdi y ((di y u).symm.trans (h.trans (di y v)))
  have hjd : Function.Injective (mfderiv RF RL incl 1) := by
    refine injective_mfderiv_one incl Subtype.val_injective
      (hj'.mdifferentiable (by simp)) ?_
    intro g
    have hl : ContMDiff RL RL ∞ (fun x : G => incl g * x) :=
      contMDiff_const.mul contMDiff_id
    exact hl.mdifferentiable (by simp) 1
  have hs (g : G) : g ∈ range incl ↔ (fun x : X => g • x) '' range i = range i := by
    change g ∈ range incl ↔ g ∈ Stab
    exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨g,h⟩,rfl⟩⟩
  have ht := stabilizer_tangent_iff hi' hid hei (hj' 1) hjd
    (show Topology.IsEmbedding incl from Topology.IsEmbedding.subtypeVal) hs a
  constructor
  · rintro ⟨b,hb⟩ y
    obtain ⟨v,hv⟩ := ht.mp ⟨b,(dj b).trans hb⟩ y
    exact ⟨v,(di y v).symm.trans (hv.trans (real_inverseGenerator ha (i y) a))⟩
  · intro h
    have hh (y : Y) : ∃ v, mfderiv RA RE i y v = fundamental G L E (i y) a := by
      obtain ⟨v,hv⟩ := h y
      exact ⟨v,(di y v).trans (hv.trans (real_inverseGenerator ha (i y) a).symm)⟩
    obtain ⟨b,hb⟩ := ht.mpr hh
    exact ⟨b,(dj b).symm.trans hb⟩


/-- Li–Sheng, Lemma 5.16. The image of the stabilizer Lie algebra is
exactly the set of infinitesimal fields tangent along the submanifold. -/
theorem complex_stabilizer_image
    (ha : MDifferentiable (ModelWithCorners.prod CL CE) CE
      (fun p : G × X => p.1 • p.2))
    (hi : MDifferentiable CA CE i)
    (hdi : ∀ y, Function.Injective (mfderiv CA CE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : MDifferentiable CF CL incl) :
    range (fun b : F => inverseGenerator G L E (mfderiv CF CL incl 1 b)) =
      {V : X → E | V ∈ range (inverseGenerator G L E (X := X)) ∧
        ∀ y, ∃ v, mfderiv CA CE i y v = V (i y)} := by
  ext V
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨mfderiv CF CL incl 1 b,rfl⟩,
      (complex_stabilizer_tangent_iff ha hi hdi hei hj _).mp ⟨b,rfl⟩⟩
  · rintro ⟨⟨a,rfl⟩,ha'⟩
    obtain ⟨b,hb⟩ := (complex_stabilizer_tangent_iff ha hi hdi hei hj a).mpr ha'
    exact ⟨b,congrArg (inverseGenerator G L E (X := X)) hb⟩

/-- The normal-quotient computation of Propositions 5.17 and 5.19
in a reduction frame. The same coefficient criterion works for
Higgs forms and for the horizontal part of a connection. -/
theorem reduction_frame_normal {B : Type*} [AddCommGroup B] [Module ℂ B]
    (ha : MDifferentiable (ModelWithCorners.prod CL CE) CE
      (fun p : G × X => p.1 • p.2))
    (hi : MDifferentiable CA CE i)
    (hdi : ∀ y, Function.Injective (mfderiv CA CE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : MDifferentiable CF CL incl)
    (α : B → L) (hα : ∀ v, ∃ b : F, mfderiv CF CL incl 1 b = α v)
    (y : Y) (v : B) :
    let d := (mfderiv CA CE i y).toLinearMap
    let w : TangentSpace CE (i y) := inverseGenerator G L E (α v) (i y)
    d.range.mkQ w = 0 ∧
      (v,w) ∈ ((LinearMap.id : B →ₗ[ℂ] B).prodMap d).range ∧
      ∀ u, d.range.mkQ (d u - w) = 0 := by
  obtain ⟨z,hz⟩ := (complex_stabilizer_tangent_iff ha hi hdi hei hj (α v)).mp (hα v) y
  dsimp only
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2 ⟨z,hz⟩,
    ⟨(v,z),Prod.ext rfl hz⟩,fun u => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact ⟨u-z,by rw [map_sub]; exact congrArg (_ - ·) hz⟩

end NonlinearBKNMorphism.Subfibrations
