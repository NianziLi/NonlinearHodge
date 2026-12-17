import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalForms
import ComplexFiberBundle.Geometry.HodgeVariation.RechartCoordinates

noncomputable section
open Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- When two real charts describe the same holomorphic coordinates and
coefficient, the differential of the real coordinate change intertwines
the two complex structures and pulls back the relative form. -/
theorem Patch.changed_values {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {C : Patch B F E Z} {D : Patch B F E' Z} {p : B × E} {f : E → E'}
    (hc : p ∈ C.c.source) (hd : (p.1,f p.2) ∈ D.c.source)
    (hf : DifferentiableAt ℝ f p.2)
    (he : ∀ᶠ q in 𝓝 p, D.c (q.1,f q.2) = C.c q) (ha : D.a = C.a) :
    (∀ w, fderiv ℝ f p.2 (C.K p w) = D.K (p.1,f p.2) w) ∧
    (∀ w, fderiv ℝ f p.2 (C.J p w) = D.J (p.1,f p.2) (fderiv ℝ f p.2 w)) ∧
    ∀ w, C.Φ p w = D.Φ (p.1,f p.2) (fderiv ℝ f p.2 w) := by
  have hC := (C.smooth.contDiffAt (C.c.open_source.mem_nhds hc)).differentiableAt (by simp)
  have hD := (D.smooth.contDiffAt (D.c.open_source.mem_nhds hd)).differentiableAt (by simp)
  have ht := (ContinuousLinearMap.fst ℝ B E).hasFDerivAt.prodMk
    (hf.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ B E).hasFDerivAt)
  have eq (w : B × E) :
      fderiv ℝ D.c (p.1,f p.2) (w.1,fderiv ℝ f p.2 w.2) = fderiv ℝ C.c p w :=
    DFunLike.congr_fun ((hD.hasFDerivAt.comp p ht).unique
      (hC.hasFDerivAt.congr_of_eventuallyEq he)) w
  have hI (w : B × E) :
      ((C.I p w).1,fderiv ℝ f p.2 (C.I p w).2) =
        D.I (p.1,f p.2) (w.1,fderiv ℝ f p.2 w.2) := by
    apply D.deriv_injective _ hd
    rw [eq,C.coord_I _ hc,D.coord_I _ hd,eq]
  refine ⟨?_,?_,?_⟩
  · intro w
    change fderiv ℝ f p.2 (C.I p (w,0)).2 = (D.I (p.1,f p.2) (w,0)).2
    simpa only [map_zero] using congrArg Prod.snd (hI (w,0))
  · intro w
    exact congrArg Prod.snd (hI (0,w))
  · intro w
    have hw : fderiv ℝ D.c (p.1,f p.2) (0,fderiv ℝ f p.2 w) =
        fderiv ℝ C.c p (0,w) := eq (0,w)
    rw [C.Φ_apply,D.Φ_apply,ha,he.self_of_nhds,hw]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
open BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E E' Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P S G ι κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {A' : Atlas P E' S G κ} {U : Set B}

open Rechart

/-- The derivative of the real transition carries the mixed block and
intertwines the vertical complex structures. It pulls back the relative
one-form without a coefficient change. -/
theorem Coordinates.rechart_values (R : Coordinates A U F Z) (A' : Atlas P E' S G κ)
    (h : SmoothBundleMap A A' id) (h' : SmoothBundleMap A' A id)
    {b : B} {p : P} {i : ι} {j : κ}
    (hb : b ∈ U) (hi : p ∈ (A.c i).source) (hj : p ∈ (A'.c j).source) :
    let R' := R.rechart A' h h'
    let d := fderiv ℝ (A'.c j ∘ (A.c i).symm) (A.c i p)
    (∀ w, d (R.K i (b,A.c i p) w) = R'.K j (b,A'.c j p) w) ∧
    (∀ w, d (R.J i (b,A.c i p) w) = R'.J j (b,A'.c j p) (d w)) ∧
    ∀ w, R.Φ i (b,A.c i p) w = R'.Φ j (b,A'.c j p) (d w) := by
  let R' := R.rechart A' h h'
  obtain ⟨C,hC,hc⟩ := R.cover i (b,A.c i p) ⟨hb,(A.c i).map_source hi⟩
  let D := moved h h' i j C
  have hD : D ∈ R'.charts j := ⟨i,C,hC,rfl⟩
  have hd : (b,A'.c j p) ∈ D.c.source := (moved_mem h h' hj).mpr ⟨hi,hc⟩
  let f := A'.c j ∘ (A.c i).symm
  have hf : DifferentiableAt ℝ f (A.c i p) := (h p i j hi hj).differentiableAt (by simp)
  have e : f (A.c i p) = A'.c j p := congrArg (A'.c j) ((A.c i).left_inv hi)
  have hv : ∀ᶠ q in 𝓝 (b,A.c i p), D.c (q.1,f q.2) = C.c q := by
    have ht : ContinuousAt (fun q : B × E => (A.c i).symm q.2) (b,A.c i p) :=
      ((A.c i).symm.continuousAt ((A.c i).map_source hi)).comp
        (f := Prod.snd) continuousAt_snd
    have hy : (A.c i).symm (A.c i p) ∈ (A'.c j).source := by rwa [(A.c i).left_inv hi]
    filter_upwards [ht.eventually ((A'.c j).open_source.eventually_mem hy),
      continuousAt_snd.eventually ((A.c i).open_target.eventually_mem
        ((A.c i).map_source hi))] with q hq hq'
    have eq := moved_at h h' C i q.1 hq
    rw [(A.c i).right_inv hq'] at eq
    exact eq
  have hv' := Patch.changed_values (D := D) (f := f) hc
    (show (b,f (A.c i p)) ∈ D.c.source by rwa [e]) hf hv rfl
  dsimp only at hv'
  rw [e] at hv'
  obtain ⟨k,j₀,φ⟩ := R.values hC hc
  obtain ⟨k',j₀',φ'⟩ := R'.values hD hd
  dsimp only
  rw [k,j₀,φ,k',j₀',φ']
  exact hv'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
