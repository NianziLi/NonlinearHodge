import NonlinearBKNMorphism.Geometry.Correspondence.RechartManifold

/-!
# Transport of a Kähler metric to a new model space
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry SuspendedMetric
open Filter Set
open scoped Manifold ContDiff Topology
universe u
set_option maxHeartbeats 750000

variable (Y : ComplexManifold.{u}) {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃L[ℂ] Y.model)
  (g : Tensor Y)

local notation "V" => Y.model
local notation "X" => Y.carrier
local notation "W" => ComplexManifold.model (space Y b)
local notation "X'" => ComplexManifold.carrier (space Y b)
local notation "J" => 𝓘(ℂ,V)
local notation "Q" => 𝓘(ℂ,W)

local instance realModel (Z : ComplexManifold.{u}) : NormedSpace ℝ Z.model :=
  NormedSpace.restrictScalars ℝ ℂ Z.model
local instance realTower (Z : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Z.model :=
  IsScalarTower.restrictScalars ℝ ℂ Z.model

def model : W ≃L[ℂ] V := b
local notation "M" => model Y b

def metric : Tensor (space Y b) :=
  ⟨fun p => g.eval (back Y b p.1,M p.2.1,M p.2.2)⟩

def oldParameter (φ : W → X') : V → X := back Y b ∘ φ ∘ (M).symm

theorem oldParameter_jac {φ : W → X'} {z : W} (h : MDifferentiableAt Q Q φ z) (u : W) :
    (show V from mfderiv J J (oldParameter Y b φ) (M z) (M u)) =
      M (mfderiv Q Q φ z u) := by
  have hb : MDifferentiableAt J Q (M).symm (M z) :=
    mdifferentiableAt_iff_differentiableAt.mpr (M).symm.differentiableAt
  have hh := (back_diff Y b _).comp z h
  have hs : MDifferentiableAt Q J (back Y b ∘ φ) ((M).symm (M z)) := by
    rw [(M).symm_apply_apply]
    exact hh
  have hd := mfderiv_comp (M z) hs hb
  rw [(M).symm_apply_apply,mfderiv_comp z (back_diff Y b _) h,mfderiv_eq_fderiv,
    (M).symm.hasFDerivAt.fderiv] at hd
  refine (DFunLike.congr_fun hd (M u)).trans ?_
  change (show V from mfderiv Q J (back Y b) (φ z) (mfderiv Q Q φ z ((M).symm (M u)))) = _
  rw [(M).symm_apply_apply]
  exact back_jac Y b _ _

theorem oldParameter_hol {O : Set W} {φ : W → X'} (h : MDifferentiableOn Q Q φ O) :
    MDifferentiableOn J J (oldParameter Y b φ) ((model Y b).symm ⁻¹' O) := by
  exact (back_diff Y b).comp_mdifferentiableOn (h.comp
    (mdifferentiable_iff_differentiable.mpr (model Y b).symm.differentiable).mdifferentiableOn
      (fun _ hz => hz))

theorem coefficient_eq {O : Set W} (ho : IsOpen O)
    {φ : W → X'} (h : MDifferentiableOn Q Q φ O) (a w : W) :
    EqOn (coefficient (space Y b) (metric Y b g) φ a w)
      (coefficient Y g (oldParameter Y b φ) (M a) (M w) ∘ model Y b) O := by
  intro z hz
  have hd := oldParameter_jac Y b (h.mdifferentiableAt (ho.mem_nhds hz))
  change g.eval (back Y b (φ z),M (mfderiv Q Q φ z a),M (mfderiv Q Q φ z w)) =
    g.eval (oldParameter Y b φ (M z),mfderiv J J (oldParameter Y b φ) (M z) (M a),
      mfderiv J J (oldParameter Y b φ) (M z) (M w))
  refine congrArg g.eval (Prod.ext ?_ (Prod.ext (hd a).symm (hd w).symm))
  change back Y b (φ z) = oldParameter Y b φ (M z)
  simp only [oldParameter,Function.comp_apply,(M).symm_apply_apply]

theorem kahler (hg : Kahler Y g) : Kahler (space Y b) (metric Y b g) where
  add y a w u := by
    change g.eval (back Y b y,M a,M (w + u)) = g.eval (back Y b y,M a,M w) + g.eval (back Y b y,M a,M u)
    rw [map_add,hg.add]
  smul c y a w := by
    change g.eval (back Y b y,M a,M (c • w)) = c * g.eval (back Y b y,M a,M w)
    rw [map_smul,hg.smul]
  hermitian y a w := hg.hermitian _ _ _
  positive y a ha := hg.positive _ _ ((map_ne_zero_iff b b.injective).mpr ha)
  smooth ho φ h a w := by
    have hd := hg.smooth (ho.preimage (model Y b).symm.continuous) (oldParameter Y b φ)
      (oldParameter_hol Y b h) (M a) (M w)
    have hc : ContDiff ℝ ∞ (model Y b) := (model Y b).contDiff.restrict_scalars ℝ
    exact (hd.comp hc.contDiffOn (fun z hz => by
      rwa [mem_preimage,ContinuousLinearEquiv.symm_apply_apply])).congr (coefficient_eq Y b g ho h a w)
  closed ho φ h x hx u v w := by
    rename_i O
    let A := model Y b
    have hO := ho.preimage A.symm.continuous
    have ht := oldParameter_hol Y b h
    have hz : A x ∈ A.symm ⁻¹' O := by
      rw [mem_preimage,A.symm_apply_apply]
      exact hx
    have de (a d t : W) :
        fderiv ℝ (fun z => (coefficient (space Y b) (metric Y b g) φ a d z).im) x t =
        fderiv ℝ (fun z => (coefficient Y g (oldParameter Y b φ) (A a) (A d) z).im)
          (A x) (A t) := by
      let F := fun z => (coefficient Y g (oldParameter Y b φ) (A a) (A d) z).im
      have he : (fun z => (coefficient (space Y b) (metric Y b g) φ a d z).im) =ᶠ[𝓝 x] F ∘ A := by
        filter_upwards [ho.mem_nhds hx] with z hh
          using congrArg Complex.im (coefficient_eq Y b g ho h a d hh)
      have hf : DifferentiableAt ℝ F (A x) := Complex.imCLM.differentiableAt.comp (A x)
        (((hg.smooth hO _ ht (A a) (A d)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      have ha : HasFDerivAt A (A.toContinuousLinearMap.restrictScalars ℝ) x :=
        (A.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      rw [he.fderiv_eq,(hf.hasFDerivAt.comp x ha).fderiv]
      rfl
    rw [de,de,de]
    exact hg.closed hO _ ht _ hz (A u) (A v) (A w)

end NonlinearBKNMorphism.Rechart
