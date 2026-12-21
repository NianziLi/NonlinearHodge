import NonlinearBKNMorphism.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity
import NonlinearBKNMorphism.Analysis.Vanishing.VectorWindows
import NonlinearBKNMorphism.Analysis.ChernLu.NormalRaw

/-!
# Relative coordinates on a holomorphic submersion along a section

The total-space charts are obtained by the holomorphic submersion
theorem. Restricting the base chart domains to the inverse images of
these charts makes them valid around the whole local graph.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Vanishing.Vector NonlinearHodge.PaperGeometry
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u

/-- A family of holomorphic projection charts containing the local graphs. -/
structure Slices (E W V : Type u) {M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace X] [ChartedSpace W X]
    (f : X → M) (s : M → X) where
  e : M → OpenPartialHomeomorph X (E × V)
  hol : ∀ p, (e p).MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E × V)
  projection : ∀ p t, t ∈ (e p).source → f t ∈ (chartAt E p).source ∧
    (e p t).1 = chartAt E p (f t)
  image : ∀ p q, q ∈ (chartAt E p).source → s q ∈ (e p).source

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X] [IsManifold 𝓘(ℂ,W) 1 X]
    {f : X → M} {s : M → X}

local notation "IW" => 𝓘(ℂ,W)
local notation "IE" => 𝓘(ℂ,E)
local notation "IT" => 𝓘(ℂ,E × V)

theorem slices_of_submersion (hf : MDifferentiable IW IE f)
    (hs : MDifferentiable IE IW s) (hr : Function.RightInverse s f)
    (onto : ∀ t, Function.Surjective (mfderiv IW IE f t))
    (dim : Module.finrank ℂ V = Module.finrank ℂ W - Module.finrank ℂ E) :
    ∃ U : Windows M, letI := U.charts E
                     Nonempty (Slices E W V f s) := by
  have hc := Submersion.contMDiff_of_open_regularity (fun _ _ ho h =>
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex ho h).of_le (by simp)) hf
  have hp (p : M) : ∃ e : OpenPartialHomeomorph X (E × V), s p ∈ e.source ∧
      (∀ t ∈ e.source, f t ∈ (chartAt E p).source ∧ (e t).1 = chartAt E p (f t)) ∧
      e.MDifferentiable IW IT := by
    obtain ⟨e,he,ho,hd⟩ := Submersion.manifold_normal_form hc (s p) (onto _) dim
    rw [hr p] at ho
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd
    exact ⟨e,he,ho,hd⟩
  choose e he ho hd using hp
  let U : Windows M := ⟨fun p => s ⁻¹' (e p).source,
    fun p => (e p).open_source.preimage hs.continuous, he⟩
  let a := fun p => (e p).restrOpen (f ⁻¹' U.patch p) ((U.opened p).preimage hf.continuous)
  refine ⟨U,?_⟩
  let _ := U.charts E
  refine ⟨{ e := a, hol := ?_, projection := ?_, image := ?_ }⟩
  · intro p
    exact ⟨fun y hy => ((hd p).mdifferentiableAt hy.1).mdifferentiableWithinAt,
      fun y hy => ((hd p).mdifferentiableAt_symm hy.1).mdifferentiableWithinAt⟩
  · intro p t ht
    exact ⟨⟨(ho p t ht.1).1,ht.2⟩,(ho p t ht.1).2⟩
  intro p q hq
  refine ⟨hq.2,?_⟩
  change f (s q) ∈ U.patch p
  rw [hr q]
  exact hq.2

namespace Slices

variable (C : Slices E W V f s)

def φ (p : M) (x : E) := (C.e p (s ((chartAt E p).symm x))).2

def graph (p : M) (x : E) := (x,C.φ p x)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsManifold IE 1 M] [IsManifold IW 1 X] in
theorem graph_eq (hr : Function.RightInverse s f) (p : M) {x : E}
    (hx : x ∈ (chartAt E p).target) :
    C.graph p x = C.e p (s ((chartAt E p).symm x)) := by
  refine Prod.ext ?_ rfl
  have h := (C.projection p _ (C.image p _ ((chartAt E p).map_target hx))).2
  rw [hr _, (chartAt E p).right_inv hx] at h
  exact h.symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsManifold IE 1 M] [IsManifold IW 1 X] in
theorem graph_mem (hr : Function.RightInverse s f) (p : M) {x : E}
    (hx : x ∈ (chartAt E p).target) : C.graph p x ∈ (C.e p).target := by
  rw [C.graph_eq hr p hx]
  exact (C.e p).map_source (C.image p _ ((chartAt E p).map_target hx))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsManifold IE 1 M] [IsManifold IW 1 X] in
theorem graph_inv (hr : Function.RightInverse s f) (p : M) {x : E}
    (hx : x ∈ (chartAt E p).target) :
    (C.e p).symm (C.graph p x) = s ((chartAt E p).symm x) := by
  rw [C.graph_eq hr p hx]
  exact (C.e p).left_inv (C.image p _ ((chartAt E p).map_target hx))

omit [FiniteDimensional ℂ W] [IsManifold IW 1 X] in
theorem φ_hol (hs : MDifferentiable IE IW s) (p : M) :
    ContDiffOn ℂ ∞ (C.φ p) (chartAt E p).target := by
  apply MultiComplexRegularity.differentiableOn_contDiffOn_complex (chartAt E p).open_target
  intro x hx
  have h := ((C.hol p).mdifferentiableAt (C.image p _ ((chartAt E p).map_target hx))).comp x
    ((hs _).comp x (symm_hol p hx))
  exact ((mdifferentiableAt_iff_differentiableAt.mp h).snd).differentiableWithinAt

def change (p q : M) (z : E × V) := (C.e q ((C.e p).symm z)).2

omit [FiniteDimensional ℂ W] [IsManifold IE 1 M] [IsManifold IW 1 X] in
theorem change_hol (p q : M) {z : E × V}
    (hz : z ∈ (C.e p).target) (hq : (C.e p).symm z ∈ (C.e q).source) :
    ContDiffAt ℂ ∞ (C.change p q) z := by
  have ho := (C.e p).isOpen_inter_preimage_symm (C.e q).open_source
  apply ContDiffOn.contDiffAt _ (ho.mem_nhds (show z ∈ _ from ⟨hz,hq⟩))
  apply MultiComplexRegularity.differentiableOn_contDiffOn_complex ho
  intro y hy
  have h := ((C.hol q).mdifferentiableAt hy.2).comp y ((C.hol p).mdifferentiableAt_symm hy.1)
  exact ((mdifferentiableAt_iff_differentiableAt.mp h).snd).differentiableWithinAt

end Slices
end NonlinearBKNMorphism.ChernLu.HomChart

