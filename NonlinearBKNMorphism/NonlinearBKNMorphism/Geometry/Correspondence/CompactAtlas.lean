import NonlinearBKNMorphism.Geometry.Correspondence.CompactLie
import NonlinearBKNMorphism.Geometry.Correspondence.CompactZeroLocus

/-!
# Real logarithm charts on a compact matrix subgroup

The polynomial extension of conjugation detects the real form near
zero in the ambient Lie algebra. Restricting the analytic logarithm
therefore gives a true inverse to the compact exponential on an open
identity neighborhood. Translate this neighborhood on the subgroup.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism.Graphs.Hamiltonian
open Filter Set
open scoped Topology Manifold ContDiff

variable (G : ReductiveGroup) (K : Subgroup G.Points)

local notation "M" => (Slot G.n → ℂ)
local notation "Z" => compactLie G K

theorem compactLie_near_zero (hk : G.CompactRealForm K) :
    ∀ᶠ v : G.Lie in 𝓝 0, G.param 1 v ∈ K ↔ v ∈ G.compactLie K := by
  obtain ⟨p,hp,he⟩ := G.compactLie_conjugate_polynomial K hk
  have hi : Function.Injective (fderiv ℂ G.ambientExp 0) := by
    rw [G.ambientExp_deriv.fderiv]
    exact Subtype.val_injective
  have h := G.compactLie_conjugation K hk
  have ha (x : G.Lie) (hx : x ∈ G.compactLie K) (i : Slot G.n) :
      p x i = starRingEnd ℂ (G.ambientExp x i) :=
    congrFun (he x (G.compactLie_exp K hk x hx)) i
  filter_upwards [h.eventually_mem_iff_coordinates G.ambientExp_diff hp hi ha] with x hx
  exact ⟨fun hm => hx.mp fun i => congrFun (he x hm) i,G.compactLie_exp K hk x⟩

namespace CompactAtlas

attribute [local instance] subgroupTopology
local instance compactTopology : IsTopologicalGroup K := G.subgroup_topologicalGroup K

private theorem exists_proj : ∃ P : G.Lie →L[ℝ] Z, ∀ z : Z, P z.val = z := by
  let T := G.compactLie K
  obtain ⟨P,hP⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  exact ⟨P.toContinuousLinearMap,fun z => DFunLike.congr_fun hP z⟩

def proj : G.Lie →L[ℝ] Z := (exists_proj G K).choose

theorem proj_apply (z : Z) : proj G K z.val = z := (exists_proj G K).choose_spec z

def exponential (hk : G.CompactRealForm K) (z : Z) : K :=
  ⟨G.param 1 z.val,G.compactLie_exp K hk z.val z.property⟩

theorem continuous_exp (hk : G.CompactRealForm K) : Continuous (exponential G K hk) :=
  (G.subgroup_isInducing K).continuous_iff.mpr
    (G.ambientExp_diff.continuous.comp continuous_subtype_val)

def cod : Set G.Lie := G.logPatch.cod ∩
  interior {v : G.Lie | G.param 1 v ∈ K ↔ v ∈ G.compactLie K}

theorem cod_open : IsOpen (cod G K) := G.logPatch.cod_open.inter isOpen_interior

theorem cod_zero (hk : G.CompactRealForm K) : (0 : G.Lie) ∈ cod G K :=
  ⟨G.logPatch.zero,mem_interior_iff_mem_nhds.mpr (G.compactLie_near_zero K hk)⟩

def log (x : K) := G.logPatch.log (G.coord x.val)

theorem log_mem {x : K} (h : G.coord x.val ∈ G.logPatch.dom) (hx : log G K x ∈ cod G K) :
    log G K x ∈ G.compactLie K := by
  have he : G.param 1 (log G K x) = x.val := G.logPatch.left x.val h
  have hm : G.param 1 (log G K x) ∈ K ↔ log G K x ∈ G.compactLie K := interior_subset hx.2
  exact hm.mp (he.symm ▸ x.property)

theorem left (hk : G.CompactRealForm K) {x : K} (h : G.coord x.val ∈ G.logPatch.dom)
    (hx : log G K x ∈ cod G K) : exponential G K hk (proj G K (log G K x)) = x := by
  rw [proj_apply G K ⟨_,log_mem G K h hx⟩]
  exact Subtype.ext (G.logPatch.left x.val h)

theorem right (hk : G.CompactRealForm K) {v : Z} (hv : v.val ∈ cod G K) :
    log G K (exponential G K hk v) = v.val := G.logPatch.right v.val hv.1

def unitChart (hk : G.CompactRealForm K) : OpenPartialHomeomorph K Z where
  toFun x := proj G K (log G K x)
  invFun := exponential G K hk
  source := {x : K | G.coord x.val ∈ G.logPatch.dom ∧ log G K x ∈ cod G K}
  target := {z : Z | z.val ∈ cod G K ∧ G.ambientExp z.val ∈ G.logPatch.dom}
  map_source' := by
    intro x h
    have he : (proj G K (log G K x)).val = log G K x :=
      congrArg Subtype.val (proj_apply G K ⟨_,log_mem G K h.1 h.2⟩)
    change _ ∈ cod G K ∧ G.ambientExp _ ∈ G.logPatch.dom
    rw [he]
    exact ⟨h.2,by
      have hl : G.matrixExp (log G K x) = x.val := G.logPatch.left x.val h.1
      rw [ambientExp,hl]
      exact h.1⟩
  map_target' := by
    intro v h
    exact ⟨h.2,by rw [right G K hk h.1]; exact h.1⟩
  left_inv' := fun _ h => left G K hk h.1 h.2
  right_inv' := by
    intro v h
    rw [right G K hk h.1,proj_apply]
  open_source := by
    refine isOpen_iff_mem_nhds.mpr fun x h => ?_
    have hd : ContinuousAt (fun x : K => G.coord x.val) x :=
      (G.subgroup_coord_continuous K).continuousAt
    have hl : ContinuousAt (log G K) x := (G.logPatch.analytic _ h.1).continuousAt.comp (f := fun r : K => G.coord r.val) hd
    exact inter_mem (hd.preimage_mem_nhds (G.logPatch.dom_open.mem_nhds h.1))
      (hl.preimage_mem_nhds ((cod_open G K).mem_nhds h.2))
  open_target := ((cod_open G K).preimage continuous_subtype_val).inter
    (G.logPatch.dom_open.preimage (G.ambientExp_diff.continuous.comp continuous_subtype_val))
  continuousOn_toFun := by
    intro x h
    have hd : ContinuousAt (fun x : K => G.coord x.val) x :=
      (G.subgroup_coord_continuous K).continuousAt
    have hl : ContinuousAt (log G K) x := (G.logPatch.analytic _ h.1).continuousAt.comp (f := fun r : K => G.coord r.val) hd
    exact ((proj G K).continuous.continuousAt.comp hl).continuousWithinAt
  continuousOn_invFun := (continuous_exp G K hk).continuousOn

theorem unit_mem (hk : G.CompactRealForm K) : (1 : K) ∈ (unitChart G K hk).source := by
  have he : log G K 1 = 0 := G.logPatch.log_unit
  exact ⟨G.logPatch.unit,he.symm ▸ cod_zero G K hk⟩

def chart (hk : G.CompactRealForm K) (x : K) : OpenPartialHomeomorph K Z :=
  (Homeomorph.mulLeft x).symm.toOpenPartialHomeomorph.trans (unitChart G K hk)

theorem chart_mem (hk : G.CompactRealForm K) (x : K) : x ∈ (chart G K hk x).source := by
  refine ⟨mem_univ _,?_⟩
  change x⁻¹ * x ∈ (unitChart G K hk).source
  rw [inv_mul_cancel]
  exact unit_mem G K hk

@[instance_reducible]
def atlas (hk : G.CompactRealForm K) : ChartedSpace Z K where
  atlas := Set.range (chart G K hk)
  chartAt := chart G K hk
  mem_chart_source := chart_mem G K hk
  chart_mem_atlas _ := mem_range_self _

end CompactAtlas
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
