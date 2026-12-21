import NonlinearBKNMorphism.Geometry.Correspondence.SheetGauge
import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Transition elements of smooth sheet frames

Near an overlap point the two sheets differ by a fixed deck element.
After this change the frames represent the same metric, hence differ
by right multiplication by an element of the compact stabilizer. Its
ambient expression is smooth, so the subgroup embedding makes the
transition smooth in the intrinsic manifold structure as well.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
  sheetGaugeAction

open Filter Global

namespace SheetGauge

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    {form : SuspendedMetric.Tensor L.Y}
    {H : PathCover K → L.G.Points ⧸ stabilizer L form}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)

variable (d d' : SheetGauge L form H E)
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p) {s : K.S.carrier}

def sectionAt (s : S) : CompactFrames L form H eqv :=
  ⟨OrbitReduction.frame L.ρ (d.frame s).p (d.frame s).g,(d.frame s).hg⟩

theorem section_projects (s : S) :
    (orbitReduction L form H eqv).π (d.sectionAt eqv s).val = s := (d.frame s).hp

/-- The inverse accounts for the left action on the principal frame
quotient, where multiplication of representatives is on the right. -/
theorem section_change (hs : s ∈ d.U) (hs' : s ∈ d'.U)
    {γ : K.PiOne} {k : K₀} (hp : branch d'.p s = γ • branch d.p s)
    (hg : d'.g s = L.ρ γ * d.g s * k.val) :
    k⁻¹ • d.sectionAt eqv s = d'.sectionAt eqv s := by
  apply Subtype.ext
  change k.val⁻¹ • OrbitReduction.frame L.ρ (d.frame s).p (d.frame s).g =
    OrbitReduction.frame L.ρ (d'.frame s).p (d'.frame s).g
  rw [OrbitReduction.frame_smul,inv_inv,d.path_eq hs,d.group_eq hs,
    d'.path_eq hs',d'.group_eq hs',hp,hg,mul_assoc,OrbitReduction.frame_change]

theorem transition_value (hs : s ∈ d.U) (hs' : s ∈ d'.U)
    {γ : K.PiOne} {k k₀ : K₀} (hp : branch d'.p s = γ • branch d.p s)
    (hg : d'.g s = L.ρ γ * d.g s * k.val)
    (hk : k₀ • d.sectionAt eqv s = d'.sectionAt eqv s) :
    k = k₀⁻¹ := by
  have he := (d.section_change d' eqv hs hs' hp hg).trans hk.symm
  have hh : (k⁻¹ : K₀).val = k₀.val :=
    (orbitReduction L form H eqv).free (d.sectionAt eqv s).val (congrArg Subtype.val he)
  exact inv_eq_iff_eq_inv.mp (Subtype.ext hh)

include eqv in
theorem overlap (hs : s ∈ d.U) (hs' : s ∈ d'.U) :
    ∃ (γ : K.PiOne) (k : S → K₀), ∀ᶠ t in 𝓝 s,
      branch d'.p t = γ • branch d.p t ∧ d'.g t = L.ρ γ * d.g t * (k t).val := by
  obtain ⟨γ,hγ⟩ := (atlas K).compare (d.in_sheet hs) (d'.in_sheet hs')
  have he : ∀ᶠ t in 𝓝 s, ∃ k : K₀, d'.g t = L.ρ γ * d.g t * k.val := by
    filter_upwards [d.openU.eventually_mem hs,d'.openU.eventually_mem hs',hγ] with t ht ht' hp
    have hp' : γ • branch d.p t = branch d'.p t := hp
    have hh : (L.ρ γ * d.g t) • form = HarmonicReduction.family form H (branch d'.p t) := by
      rw [mul_smul,d.metric t ht,← HarmonicReduction.family_equivariant L.ρ form H eqv,hp']
    let a : HarmonicReduction.Frame («G» := G) form (HarmonicReduction.family form H)
        (branch d'.p t) := ⟨L.ρ γ * d.g t,hh⟩
    let b : HarmonicReduction.Frame («G» := G) form (HarmonicReduction.family form H)
        (branch d'.p t) := ⟨d'.g t,d'.metric t ht'⟩
    obtain ⟨k,hk,_⟩ := HarmonicReduction.existsUnique_translation form a b
    exact ⟨k,congrArg Subtype.val hk.symm⟩
  classical
  let k (t : S) : K₀ := if e : ∃ k : K₀, d'.g t = L.ρ γ * d.g t * k.val then e.choose else 1
  refine ⟨γ,k,?_⟩
  filter_upwards [hγ,he] with t ht e
  exact ⟨ht.symm,by rw [show k t = e.choose from dite_eq_left e]; exact e.choose_spec⟩

section Initial

variable {A₀ B₀ K' G' S' : Type*}
    [Group K'] [TopologicalSpace K'] [Group G'] [TopologicalSpace G']
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [ChartedSpace A₀ K'] [ChartedSpace B₀ G'] [LieGroup 𝓘(ℝ,A₀) ∞ K'] [LieGroup 𝓘(ℝ,B₀) ∞ G']
    {D₀ : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
    [TopologicalSpace S'] [ChartedSpace D₀ S']

theorem smooth_of_inclusion (j : K' →* G') (hj : ContMDiff 𝓘(ℝ,A₀) 𝓘(ℝ,B₀) ∞ j)
    (he : Topology.IsEmbedding j) {k : S' → K'} {s : S'}
    (hk : ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,B₀) ∞ (j ∘ k) s) :
    ContMDiffAt 𝓘(ℝ,D₀) 𝓘(ℝ,A₀) ∞ k s := by
  have hi := injective_mfderiv_hom j he.injective (hj.mdifferentiable (by simp))
    (fun h => (show ContMDiff 𝓘(ℝ,B₀) 𝓘(ℝ,B₀) ∞ (fun g => j h * g) from
      contMDiff_const.mul contMDiff_id).mdifferentiable (by simp)) (k s)
  obtain ⟨f,hf,hfj⟩ := Graphs.Immersed.leftInverse (hj (k s)) hi
  have hc : ContinuousAt k s := he.isInducing.continuousAt_iff.mpr hk.continuousAt
  exact (hf.comp s hk).congr_of_eventuallyEq (hfj.comp_tendsto hc).symm

end Initial

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : stabilizer L form => k.val))

include eqv hj

theorem transition_of_embedding (hi : Topology.IsEmbedding (fun k : K₀ => k.val))
    (hs : s ∈ d.U) (hs' : s ∈ d'.U) :
    ∃ (γ : K.PiOne) (k : S → K₀), ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞ k s ∧
      ∀ᶠ t in 𝓝 s, branch d'.p t = γ • branch d.p t ∧ d'.g t = L.ρ γ * d.g t * (k t).val := by
  obtain ⟨γ,k,he⟩ := d.overlap d' eqv hs hs'
  refine ⟨γ,k,smooth_of_inclusion (K₀).subtype hj hi ?_,he⟩
  have h : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ (fun t => (L.ρ γ * d.g t)⁻¹ * d'.g t) s :=
    (contMDiffAt_const.mul (d.smooth s hs)).inv.mul (d'.smooth s hs')
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  rw [ht.2,inv_mul_cancel_left]
  rfl

variable [CompactSpace (stabilizer L form)] [T2Space L.G.Points]

theorem transition (hs : s ∈ d.U) (hs' : s ∈ d'.U) :
    ∃ (γ : K.PiOne) (k : S → K₀), ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞ k s ∧
      ∀ᶠ t in 𝓝 s, branch d'.p t = γ • branch d.p t ∧ d'.g t = L.ρ γ * d.g t * (k t).val :=
  d.transition_of_embedding d' eqv hj
    (hj.continuous.isClosedEmbedding Subtype.val_injective).isEmbedding hs hs'

theorem transition_at (hs : s ∈ d.U) (hs' : s ∈ d'.U)
    {k₀ : K₀} (hk : k₀ • d.sectionAt eqv s = d'.sectionAt eqv s) :
    ∃ (γ : K.PiOne) (k : S → K₀), ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞ k s ∧ k s = k₀⁻¹ ∧
      ∀ᶠ t in 𝓝 s, branch d'.p t = γ • branch d.p t ∧ d'.g t = L.ρ γ * d.g t * (k t).val := by
  obtain ⟨γ,k,hsmooth,he⟩ := d.transition d' eqv hj hs hs'
  have ht := he.self_of_nhds
  exact ⟨γ,k,hsmooth,d.transition_value d' eqv hs hs' ht.1 ht.2 hk,he⟩

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
