import NonlinearBKNMorphism.Analysis.Vanishing.VectorWindowVolume
import NonlinearBKNMorphism.Analysis.ChernLu.NativeMetric

/-!
# Restriction of the preferred base charts

Keeping the coordinate functions fixed while shrinking their domains
preserves the projection and section differentials. Transport of the
vertical metric identifies its evaluations pointwise.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Bochner Vanishing.Vector
open scoped ContDiff Topology Manifold

universe u
variable {E W M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}
    (U : Windows M)

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)

theorem restrict_map (hf : MDifferentiable IW IE f) :
    letI := U.charts E
    MDifferentiable IW IE f := by
  intro t
  have h := hf t
  simp only [mdifferentiableAt_iff] at h ⊢
  exact h

theorem restrict_section (hs : MDifferentiable IE IW s) :
    letI := U.charts E
    MDifferentiable IE IW s := by
  intro p
  have h := hs p
  simp only [mdifferentiableAt_iff] at h ⊢
  exact h

theorem restrict_df (hf : MDifferentiable IW IE f) :
    let A := df (E := E) (W := W) f
    letI := U.charts E
    df (E := E) (W := W) f = A := by
  funext t
  have h := restrict_map U hf
  simp only [df,mfderiv]
  rw [ite_eq_left (h t),ite_eq_left (hf t)]
  rfl

theorem restrict_split (hf : MDifferentiable IW IE f)
    {H : X → E →L[ℂ] W} (hH : Split f H) :
    letI := U.charts E
    Split f H := by
  intro t v
  rw [restrict_df U hf]
  exact hH t v

theorem restrict_deriv (hs : MDifferentiable IE IW s) :
    let A := fun p (v : E) => (mfderiv IE IW s p v : W)
    letI := U.charts E
    (fun p (v : E) => (mfderiv IE IW s p v : W)) = A := by
  funext p v
  have h := restrict_section U hs
  simp only [mfderiv]
  rw [ite_eq_left (h p),ite_eq_left (hs p)]
  rfl

theorem restrict_closed (Ω : Subfibrations.TwoForm E M) (hd : Subfibrations.ClosedTwo Ω) :
    let Ω₁ := U.form E Ω
    letI := U.charts E
    Subfibrations.ClosedTwo Ω₁ := by
  intro _ n p D ho hp
  have hh := hd p D ho ((U.smooth_iff E p D).mp hp)
  exact Eq.mp (congrArg (fun a => ∀ x ∈ D, extDeriv a x = 0) (U.pull_same E Ω p).symm) hh

theorem restrict_back (p : M) :
    let A := Normal.backD (B := E) p
    letI := U.charts E
    Normal.backD (B := E) p = A := by
  funext x
  have hx : let b := MDifferentiableAt IE IE (chartAt E p).symm x
            letI := U.charts E
            MDifferentiableAt IE IE (chartAt E p).symm x ↔ b := by
    simp only [mdifferentiableAt_iff]
    rfl
  simp only [Normal.backD, mfderiv]
  split <;> split
  · rfl
  · rename_i h k
    exact (k (hx.mp h)).elim
  · rename_i h k
    exact (h (hx.mpr k)).elim
  · rfl

section Kernel

private abbrev KerOf (L : X → W →L[ℂ] E) (t : X) := ↥(LinearMap.ker (L t).toLinearMap)

private abbrev MetricOf (L : X → W →L[ℂ] E) :=
  ∀ t, Graphs.Hermitian (KerOf L t)
    (ContinuousLinearMap.lsmul ℝ ℂ (E := KerOf L t) I).toLinearMap

open scoped Classical in
private def evalOf (L : X → W →L[ℂ] E) (m : MetricOf L) (t : X) (a b : W) : ℂ :=
  if ha : L t a = 0 then
    if hb : L t b = 0 then (m t).form ⟨a,ha⟩ ⟨b,hb⟩ else 0
  else 0

omit [TopologicalSpace X] in
private theorem move_metric {L K : X → W →L[ℂ] E} (h : K = L) (m : MetricOf L) :
    ∃ n : MetricOf K, evalOf K n = evalOf L m := by
  subst K
  exact ⟨m,rfl⟩

theorem restrict_metric (hf : MDifferentiable IW IE f) (m : VerticalMetric E W f) :
    let e := evaluate m
    letI := U.charts E
    ∃ n : VerticalMetric E W f, evaluate n = e :=
  move_metric (restrict_df U hf) m

end Kernel

end NonlinearBKNMorphism.ChernLu.HomChart

