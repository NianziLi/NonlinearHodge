import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Connected.Clopen

/-!
# A common typical fiber over a connected base

Two smooth product charts over the same projection identify their
fibers smoothly at any point of the overlap. Hence each diffeomorphism
class of fibers is open and closed in the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Set Filter Topology
open scoped Manifold ContDiff

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A smooth product chart with the full inverse image as its source. -/
structure ProductChart (B E W : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace B S] [ChartedSpace E T] (f : T → S)
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace W Y] where
  U : Set S
  e : OpenPartialHomeomorph T (S × Y)
  isOpen : IsOpen U
  source : e.source = f ⁻¹' U
  target : e.target = U ×ˢ univ
  proj : ∀ x ∈ e.source, (e x).1 = f x
  forward : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,B).prod 𝓘(ℝ,W)) ∞ e e.source
  inverse : ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,W)) 𝓘(ℝ,E) ∞ e.symm e.target

namespace ProductChart

variable {B E W Y Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace B S] [ChartedSpace E T] {f : T → S}
    [TopologicalSpace Y] [ChartedSpace W Y]
    [TopologicalSpace Z] [ChartedSpace W Z]
    (a : ProductChart B E W f Y) (b : ProductChart B E W f Z) {s : S}

local notation "IB" => 𝓘(ℝ,B)
local notation "IW" => 𝓘(ℝ,W)

theorem mem (ha : s ∈ a.U) (y : Y) : (s,y) ∈ a.e.target := by
  rw [a.target]
  exact ⟨ha,mem_univ y⟩

theorem over_base (ha : s ∈ a.U) (y : Y) : f (a.e.symm (s,y)) = s := by
  rw [← a.proj _ (a.e.map_target (a.mem ha y)),a.e.right_inv (a.mem ha y)]

theorem overlap (ha : s ∈ a.U) (hb : s ∈ b.U) (y : Y) :
    a.e.symm (s,y) ∈ b.e.source := by
  rwa [b.source,mem_preimage,a.over_base ha]

def change (s : S) (y : Y) : Z := (b.e (a.e.symm (s,y))).2

theorem change_left (ha : s ∈ a.U) (hb : s ∈ b.U) :
    Function.LeftInverse (b.change a s) (a.change b s) := by
  intro y
  have hm := a.overlap b ha hb y
  have he : (s,a.change b s y) = b.e (a.e.symm (s,y)) :=
    Prod.ext ((b.proj _ hm).trans (a.over_base ha y)).symm rfl
  change (a.e (b.e.symm (s,a.change b s y))).2 = y
  rw [he,b.e.left_inv hm,a.e.right_inv (a.mem ha y)]

theorem change_smooth (ha : s ∈ a.U) (hb : s ∈ b.U) :
    ContMDiff IW IW ∞ (a.change b s) := by
  intro y
  have hc : ContMDiffAt IW ((IB).prod IW) ∞ (fun z : Y => (s,z)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h := a.inverse.contMDiffAt (a.e.open_target.mem_nhds (a.mem ha y))
  have k := b.forward.contMDiffAt (b.e.open_source.mem_nhds (a.overlap b ha hb y))
  exact (k.comp y (h.comp y hc)).snd

def compare (ha : s ∈ a.U) (hb : s ∈ b.U) : Y ≃ₘ⟮IW, IW⟯ Z where
  toFun := a.change b s
  invFun := b.change a s
  left_inv := a.change_left b ha hb
  right_inv := b.change_left a hb ha
  contMDiff_toFun := a.change_smooth b ha hb
  contMDiff_invFun := b.change_smooth a hb ha

def replaceFiber (d : Y ≃ₘ⟮IW, IW⟯ Z) : ProductChart B E W f Z := by
  let h := (Diffeomorph.refl IB S ∞).prodCongr d
  exact {
    U := a.U
    e := a.e.transHomeomorph h.toHomeomorph
    isOpen := a.isOpen
    source := a.source
    target := by
      change h.symm ⁻¹' a.e.target = _
      rw [a.target]
      ext z
      exact Iff.rfl
    proj := fun x hx => a.proj x hx
    forward := h.contMDiff.comp_contMDiffOn a.forward
    inverse := a.inverse.comp h.symm.contMDiff.contMDiffOn (fun _ => id) }

variable {F : S → Type*} [∀ t, TopologicalSpace (F t)] [∀ t, ChartedSpace W (F t)]

theorem same_fiber [PreconnectedSpace S] (c : ∀ t, ProductChart B E W f (F t))
    (h : ∀ t, t ∈ (c t).U) (s₀ t : S) : Nonempty (F t ≃ₘ⟮IW, IW⟯ F s₀) := by
  let U := {s | Nonempty (F s ≃ₘ⟮IW, IW⟯ F s₀)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨d⟩
    filter_upwards [(c s).isOpen.eventually_mem (h s)] with x hx
    exact ⟨((c x).compare (c s) (h x) hx).trans d⟩
  have hc : IsOpen Uᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    filter_upwards [(c s).isOpen.eventually_mem (h s)] with x hx
    rintro ⟨d⟩
    exact hs ⟨((c s).compare (c x) hx (h x)).trans d⟩
  have heq := IsClopen.eq_univ (s := U) ⟨isOpen_compl_iff.mp hc,ho⟩
    ⟨s₀,⟨Diffeomorph.refl IW _ ∞⟩⟩
  exact show t ∈ U from heq.symm ▸ mem_univ t

end ProductChart
end NonlinearBKNMorphism.Subfibrations.ProperBundle

