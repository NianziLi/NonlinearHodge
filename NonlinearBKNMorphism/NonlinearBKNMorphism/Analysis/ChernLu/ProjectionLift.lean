import NonlinearBKNMorphism.Analysis.ChernLu.ProjectionTests

/-!
# The splitting on arbitrary projection charts

Here the total-space point is independent of the image of a section.
The projection charts cover the whole submersion. In a change of product
coordinates the complete derivative of the chart change carries one
horizontal vector to the other.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter NonlinearHodge.PaperGeometry
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 400000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M}

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)
local notation "IT" => 𝓘(ℂ,E × V)
local notation "ProdChart" => OpenPartialHomeomorph X (E × V)
local notation "c" => chartAt E

structure Adapted (W : Type u) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [ChartedSpace W X] (f : X → M) (p : M) (e : ProdChart) : Prop where
  hol : e.MDifferentiable 𝓘(ℂ,W) IT
  projection : ∀ t ∈ e.source, f t ∈ (c p).source ∧ (e t).1 = c p (f t)

theorem projection_cover [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsManifold IE 1 M] [IsManifold IW 1 X] (hf : MDifferentiable IW IE f)
    {H : X → E →L[ℂ] W} (hH : Split f H)
    (dim : Module.finrank ℂ V = Module.finrank ℂ W - Module.finrank ℂ E) (t : X) :
    ∃ e : ProdChart, t ∈ e.source ∧ Adapted W f (f t) e := by
  have hc := Submersion.contMDiff_of_open_regularity (fun _ _ ho h =>
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex ho h).of_le (by simp)) hf
  have ht : Function.Surjective (mfderiv IW IE f t) := fun v => ⟨H t v,hH t v⟩
  obtain ⟨e,he,ho,hd⟩ := Submersion.manifold_normal_form hc t ht dim
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd
  exact ⟨e,he,hd,ho⟩

namespace Adapted

variable [IsManifold 𝓘(ℂ,E) 1 M] {p q : M} {a b : OpenPartialHomeomorph X (E × V)} {t : X}
    (A : Adapted W f p a) (B : Adapted W f q b)
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) {H : X → E →L[ℂ] W} (hH : Split f H)

omit [IsManifold IE 1 M] in
include A in
theorem test {P : M → ProdChart → Prop} (h : OnProducts W f P) : P p a :=
  h p a A.hol A.projection

include A hf hH in
theorem horizontal (ha : t ∈ a.source) (v : E) :
    mfderiv IW IT a t (H t (backD p (c p (f t)) v)) = (v,coordinates H p a (a t) v) := by
  obtain ⟨ht,he⟩ := A.projection t ha
  have hh : ContinuousLinearMap.fst ℂ E V ∘ a =ᶠ[𝓝 t] c p ∘ f :=
    (a.open_source.eventually_mem ha).mono fun y hy => (A.projection y hy).2
  have hd := hh.mfderiv_eq (I := IW) (I' := IE)
  let L := ContinuousLinearMap.fst ℂ E V
  rw [mfderiv_comp t L.differentiableAt.mdifferentiableAt (A.hol.mdifferentiableAt ha),
    mfderiv_comp t (chart_hol p ht) (hf t),mfderiv_eq_fderiv,L.fderiv] at hd
  apply Prod.ext
  · have hs := Slices.chartD_back ((c p).map_source ht) v
    rw [(c p).left_inv ht] at hs
    have h₁ : L (mfderiv IW IT a t (H t (backD p (c p (f t)) v))) =
        chartD p (f t) (df (E := E) (W := W) f t (H t (backD p (c p (f t)) v))) :=
      DFunLike.congr_fun hd _
    rw [hH] at h₁
    exact h₁.trans hs
  let D := fun x : X => (mfderiv IW IT a x : W →L[ℂ] E × V)
  change (D t _).2 = (D (a.symm (a t)) (H (a.symm (a t)) (backD p (a t).1 v))).2
  rw [a.left_inv ha,he]

include A B hf hH in
theorem change (ha : t ∈ a.source) (hb : t ∈ b.source) (v : E) :
    fderiv ℂ (b ∘ a.symm) (a t) (v,coordinates H p a (a t) v) =
      (fderiv ℂ (c q ∘ (c p).symm) (a t).1 v,
        coordinates H q b (b t) (fderiv ℂ (c q ∘ (c p).symm) (a t).1 v)) := by
  obtain ⟨hp,he⟩ := A.projection t ha
  have hq := (B.projection t hb).1
  have hij : a.symm ∘ a =ᶠ[𝓝 t] id :=
    (a.open_source.eventually_mem ha).mono fun _ h => a.left_inv h
  have hi := hij.mfderiv_eq (I := IW) (I' := IW)
  have ht := A.hol.mdifferentiableAt_symm (a.map_source ha)
  rw [mfderiv_comp t ht (A.hol.mdifferentiableAt ha),mfderiv_id] at hi
  have hb' : a.symm (a t) ∈ b.source := by rwa [a.left_inv ha]
  have hh := mfderiv_comp (a t) (B.hol.mdifferentiableAt hb') ht
  rw [mfderiv_eq_fderiv,a.left_inv ha] at hh
  have hx : (c p).symm (c p (f t)) ∈ (c q).source := by rwa [(c p).left_inv hp]
  have hc := mfderiv_comp _ (chart_hol q hx) (symm_hol p ((c p).map_source hp))
  rw [mfderiv_eq_fderiv,(c p).left_inv hp] at hc
  have hd : fderiv ℂ (c q ∘ (c p).symm) (a t).1 v =
      chartD q (f t) (backD p (c p (f t)) v) := by
    rw [he]
    exact DFunLike.congr_fun hc v
  let w := H t (backD p (c p (f t)) v)
  have hw : mfderiv IT IW a.symm (a t) (mfderiv IW IT a t w) = w := DFunLike.congr_fun hi w
  have hh' (u : E × V) : fderiv ℂ (b ∘ a.symm) (a t) u =
      mfderiv IW IT b t (mfderiv IT IW a.symm (a t) u) := DFunLike.congr_fun hh u
  rw [← A.horizontal hf hH ha,← B.horizontal hf hH hb,hd,backD_chart q _ hq]
  exact (hh' _).trans (congrArg (fun y : W => mfderiv IW IT b t y) hw)

end Adapted
end NonlinearBKNMorphism.ChernLu.HomChart
