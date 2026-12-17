import ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTopology
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private component_saturated readComponent readComponent_eq component_pin from ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart
open private pin_mem from ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

variable {Δ Δ' : Type*} {A : Δ → Type*} {A' : Δ' → Type*}
    {r : ∀ d, Plots (A d)} {r' : ∀ d, Plots (A' d)}
    {M : Type*} [TopologicalSpace M]

/-- A change between two presentations of an open subset of one
space. The hypothesis on families only compares one bundle type on
each side, and only on the actual overlap. -/
theorem sum_chart_change
    (hr : ∀ d, ParamStable (r d)) (hl : ∀ d, Descent.Local (r d))
    (hr' : ∀ d, ParamStable (r' d))
    (p : (Σ d, A d) → M) (p' : (Σ d, A' d) → M)
    (hp : let _ := familyTopology (sumPlots r); Topology.IsOpenEmbedding p)
    (hp' : let _ := familyTopology (sumPlots r'); Topology.IsOpenEmbedding p')
    (ht : ∀ (d : Δ) (d' : Δ') (T : Parameter) (v : T.Pts → A d) (v' : T.Pts → A' d'),
      (∀ t, p ⟨d,v t⟩ = p' ⟨d',v' t⟩) → Saturated (r d) T v → r' d' T v')
    (C : GeometricChart (sumPlots r)) (C' : GeometricChart (sumPlots r'))
    (a : C.D.Pts) (a' : C'.D.Pts) (h : p (C.c a) = p' (C'.c a')) :
    ∃ F : Coord C.D.dim → Coord C'.D.dim, F a.val = a'.val ∧
      (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ F z) ∧
      ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
        u.val = z ∧ u'.val = F z ∧ p (C.c u) = p' (C'.c u') := by
  let _ := familyTopology (sumPlots r)
  let _ := familyTopology (sumPlots r')
  let d := (C.c a).1
  let d' := (C'.c a').1
  let U := {v : C.D.Pts | (C.c v).1 = d}
  let U' := {v : C'.D.Pts | (C'.c v).1 = d'}
  have ho : IsOpen U :=
    saturated_preimage_open (sumPlots.component_open (r := r) d) C.saturated
  have ho' : IsOpen U' :=
    saturated_preimage_open (sumPlots.component_open (r := r') d') C'.saturated
  let W := U ∩ (p ∘ C.c) ⁻¹' ((p' ∘ C'.c) '' U')
  have hW : IsOpen W := ho.inter
    ((hp'.isOpenMap.comp (chart_embedding C').isOpenMap U' ho').preimage
      (hp.continuous.comp (chart_embedding C).continuous))
  have ha : a ∈ W := ⟨rfl,a',rfl,h.symm⟩
  let T := paramPart C.D W hW
  let j := pin C.D W hW
  let x : T.Pts := ⟨a.val,a,ha,rfl⟩
  have hw (y : T.Pts) : j y ∈ W := pin_mem C.D W hW y
  choose l hl' he using
    (show ∀ y : T.Pts, ∃ z ∈ U', p' (C'.c z) = p (C.c (j y)) from fun y => (hw y).2)
  have hx : l x = a' := C'.inj (hp'.injective ((he x).trans h))
  let f (y : T.Pts) := readComponent d ⟨C.c (j y),(hw y).1⟩
  let g (y : T.Pts) := readComponent d' ⟨C'.c (l y),hl' y⟩
  have hf (y : T.Pts) : Sigma.mk d (f y) = C.c (j y) := readComponent_eq d _
  have hg (y : T.Pts) : Sigma.mk d' (g y) = C'.c (l y) := readComponent_eq d' _
  have hf' : Saturated (r d) T f := by
    apply component_saturated hr (hl d)
    simp only [hf]
    exact Descent.stable _ _ _ _ _ C.saturated (component_pin C.D W hW).1
  have hg' : r' d' T g := ht d d' T f g
    (fun y => by rw [hf,hg,he]) hf'
  have hh : ParamHol T C'.D l := by
    have hv := sumPlots.mk (r := r') (hr' d') hg'
    simp only [hg] at hv
    exact C'.read T l hv
  obtain ⟨F,hF,hv⟩ := hh.2 x
  have hT : IsOpen T.region := C.openD.isOpenMap_subtype_val W hW
  refine ⟨F,hv.self_of_nhds.trans (congrArg Subtype.val hx),hF,?_⟩
  have hn := hT.isOpenMap_subtype_val.image_mem_nhds hv
  filter_upwards [hn] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact ⟨j y,l y,rfl,hy.symm,(he y).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
