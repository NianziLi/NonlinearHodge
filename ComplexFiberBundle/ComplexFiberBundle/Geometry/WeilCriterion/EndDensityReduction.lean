import ComplexFiberBundle.Geometry.WeilCriterion.EndDensityBase
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

/-! # The Dolbeault derivative of a smooth splitting of an endomorphism cocycle -/

noncomputable section
open TopologicalSpace Topology Set Filter
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality


variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "EndV" => V →L[ℂ] V
local notation "IC" => 𝓘(ℂ,ℂ)

section General

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

private theorem smoothCoefficient {U : Set ℂ} (ho : IsOpen U) {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun z => dbar f z 1) U := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (hf.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
  have h' (v : ℂ) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) z :=
    h.clm_apply contDiffAt_const
  exact (((h' 1).add ((h' (Complex.I • (1 : ℂ))).const_smul Complex.I)).const_smul
    ((2 : ℂ)⁻¹)).contDiffWithinAt

private theorem derivativeChange {u : ℂ} {f g h : ℂ → W}
    {r : ℂ → ℂ} {T : ℂ → W →L[ℂ] W}
    (hr : DifferentiableAt ℂ r u) (hg : DifferentiableAt ℝ g (r u))
    (hT : DifferentiableAt ℂ T u) (hh : DifferentiableAt ℂ h u)
    (he : f =ᶠ[𝓝 u] fun y => T y (g (r y)) - h y) :
    dbar f u 1 = star (fderiv ℂ r u 1) • T u (dbar g (r u) 1) := by
  have hc : DifferentiableAt ℝ (fun y => g (r y)) u := hg.comp u (hr.restrictScalars ℝ)
  have ev := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := W)).hasFDerivAt
    (T u, g (r u))
  have ht : DifferentiableAt ℝ (fun y => T y (g (r y))) u :=
    (ev.differentiableAt.restrictScalars ℝ).comp (f := fun y => (T y, g (r y))) u
      ((hT.restrictScalars ℝ).prodMk hc)
  rw [dbar_congr_germ he,dbar_sub_holomorphic ht hh,dbar_frame hT hc]
  change T u (dbar (g ∘ r) u 1) = _
  rw [dbar_comp_holomorphic hg hr]
  have hs : dbar g (r u) (fderiv ℂ r u 1) =
      star (fderiv ℂ r u 1) • dbar g (r u) 1 := by
    simpa [dbar] using
      antiPart_smul (fderiv ℝ g (r u)) (fderiv ℂ r u 1) (1 : ℂ)
  rw [hs,map_smul]

end General

private theorem overlapFrame {i j : ι} {s : S} (hi : s ∈ O i) (hj : s ∈ O j)
    (z : EndCocycle e A) (b : ι → ℂ → EndV)
    (he : ∀ i j s, s ∈ O i → s ∈ O j → ∀ w,
      J i j s 1 • b j (e.chart j s) (A.T i j s w) =
        A.T i j s (b i (e.chart i s) w) + z.form i j s 1 w) :
    b i (e.chart i s) =
      (J i j s 1) • (A.T j i s).comp ((b j (e.chart j s)).comp (A.T i j s)) -
      (A.T j i s).comp (z.form i j s 1) := by
  apply ContinuousLinearMap.ext
  intro w
  change b i (e.chart i s) w = J i j s 1 • A.T j i s (b j (e.chart j s) (A.T i j s w)) -
    A.T j i s (z.form i j s 1 w)
  rw [← map_smul,he i j s hi hj,map_add,A.cocycle i j i s hi hj hi,A.refl i s hi,
    add_sub_cancel_right]

/-- Holomorphic terms in a splitting disappear under the Dolbeault derivative.
The two scalar factors in the density arise separately from the cotangent
transition and from conjugate linearity in the differentiated direction. -/
theorem density_of_partition
    (z : EndCocycle e A) (b : ι → ℂ → EndV)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target)
    (he : ∀ i j s, s ∈ O i → s ∈ O j → ∀ w,
      J i j s 1 • b j (e.chart j s) (A.T i j s w) =
        A.T i j s (b i (e.chart i s) w) + z.form i j s 1 w) :
    Density e A (fun i u => dbar (b i) u 1) := by
  refine ⟨fun i => smoothCoefficient (e.chart i).open_target (hb i),?_⟩
  intro i j s hi hj
  let c := e.chart i
  let u := c s
  let r := (e.chart j) ∘ c.symm
  let P := A.T j i ∘ c.symm
  let Q := A.T i j ∘ c.symm
  let B := z.form i j ∘ c.symm
  let m := ContinuousLinearMap.compL ℂ V V V
  let T : ℂ → EndV →L[ℂ] EndV := fun y =>
    (fderiv ℂ r y 1) • (m (P y)).comp (m.flip (Q y))
  let h : ℂ → EndV := fun y => (P y).comp (B y 1)
  have hu : u ∈ c.target := c.map_source (e.mem hi)
  have hc : c.symm u = s := c.left_inv (e.mem hi)
  have hru : r u = e.chart j s := congrArg (e.chart j) hc
  have hp : P u = A.T j i s := congrArg (A.T j i) hc
  have hq : Q u = A.T i j s := congrArg (A.T i j) hc
  have hv : fderiv ℂ r u = J i j s := (e.change i j s hi hj).symm
  have hs : Tendsto c.symm (𝓝 u) (𝓝 s) := by
    simpa only [hc] using (c.continuousAt_symm hu).tendsto
  have near : ∀ᶠ y in 𝓝 u, y ∈ c.target ∧ c.symm y ∈ O i ∧ c.symm y ∈ O j :=
    by
      filter_upwards [c.open_target.mem_nhds hu,hs ((O i).isOpen.mem_nhds hi),
        hs ((O j).isOpen.mem_nhds hj)] with y hy hyi hyj
      exact ⟨hy,hyi,hyj⟩
  have dr : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ r y := by
    filter_upwards [near] with y hy
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((e.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hy.2.2)).comp y
        ((e.invHol i).mdifferentiableAt (c.open_target.mem_nhds hy.1)))
  have dP : DifferentiableAt ℂ P u :=
    e.in_chart hi ((A.hol j i).mdifferentiableAt
      (((O j).isOpen.inter (O i).isOpen).mem_nhds ⟨hj,hi⟩))
  have dQ : DifferentiableAt ℂ Q u :=
    e.in_chart hi ((A.hol i j).mdifferentiableAt
      (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩))
  have dB : DifferentiableAt ℂ B u :=
    e.in_chart hi ((z.hol i j).mdifferentiableAt
      (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩))
  have dh : DifferentiableAt ℂ h u :=
    dP.clm_comp (dB.clm_apply (differentiableAt_const (1 : ℂ)))
  have dT : DifferentiableAt ℂ T u :=
    ((MultiComplexRegularity.differentiableAt_jacobian dr).clm_apply (differentiableAt_const (1 : ℂ))).smul
      ((m.differentiableAt.comp u dP).clm_comp (m.flip.differentiableAt.comp u dQ))
  have dg : DifferentiableAt ℝ (b j) (r u) := by
    rw [hru]
    exact ((hb j).contDiffAt ((e.chart j).open_target.mem_nhds
      ((e.chart j).map_source (e.mem hj)))).differentiableAt (by simp)
  have eq : b i =ᶠ[𝓝 u] fun y => T y (b j (r y)) - h y := by
    filter_upwards [near] with y hy
    have h' := overlapFrame e A hy.2.1 hy.2.2 z b he
    rw [e.change i j _ hy.2.1 hy.2.2,show e.chart i (c.symm y) = y from c.right_inv hy.1] at h'
    exact h'
  have out := derivativeChange dr.self_of_nhds dg dT dh eq
  change dbar (b i) u 1 = star (fderiv ℂ r u 1) •
    ((fderiv ℂ r u 1) • (P u).comp ((dbar (b j) (r u) 1).comp (Q u))) at out
  rw [hru,hp,hq,hv,smul_comm,← mul_smul] at out
  exact out

end ComplexFiberBundle.Cohomology.SerreDuality
end

/-! # Subtract a smooth primitive to recover an exact holomorphic cocycle -/

noncomputable section
open TopologicalSpace Topology Set Filter
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace ComplexFiberBundle.Cohomology.SerreDuality


variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : CurveFrames O J) (A : Remak.Bundle O V)

local notation "E" => V →L[ℂ] V
local notation "IC" => 𝓘(ℂ,ℂ)

private theorem holomorphicDifference {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    {f g : ℂ → W} {x : ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : dbar g x 1 = dbar f x 1) : DifferentiableAt ℂ (f - g) x := by
  apply differentiableAt_of_dbar_eq_zero (hf.sub hg)
  have atOne : dbar (f - g) x 1 = dbar f x 1 - dbar g x 1 := by
    simp only [dbar, fderiv_sub hf hg, antiPart_apply, sub_apply, smul_sub, smul_add]
    abel
  rw [he,sub_self] at atOne
  apply ContinuousLinearMap.ext
  intro v
  have h : dbar (f - g) x (v • (1 : ℂ)) = star v • dbar (f - g) x 1 :=
    antiPart_smul _ v 1
  rw [smul_eq_mul,mul_one,atOne,smul_zero] at h
  exact h

/-- A smooth solution with the global cotangent transformation law
removes the antiholomorphic derivative of the original cochain. -/
theorem exact_of_partition
    (z : EndCocycle e A) (b : ι → ℂ → E)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (e.chart i).target)
    (he : ∀ i j s, s ∈ O i → s ∈ O j → ∀ w,
      J i j s 1 • b j (e.chart j s) (A.T i j s w) =
        A.T i j s (b i (e.chart i s) w) + z.form i j s 1 w)
    (ha : ExactDensity e A (fun i u => dbar (b i) u 1)) : z.Exact := by
  obtain ⟨p,hp,hT,hd⟩ := ha
  let L : E →L[ℂ] ℂ →L[ℂ] E := (ContinuousLinearMap.lsmul ℂ ℂ).flip
  refine ⟨fun i s => L ((b i - p i) (e.chart i s)),?_,?_⟩
  · intro i s hs
    have hm := (e.chart i).map_source (e.mem hs)
    have hn := (e.chart i).open_target.mem_nhds hm
    have h := holomorphicDifference
      (((hb i).contDiffAt hn).differentiableAt (by simp))
      (((hp i).contDiffAt hn).differentiableAt (by simp)) (hd i _ hm)
    have h' : MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] E) (L ∘ (b i - p i)) (e.chart i s) :=
      mdifferentiableAt_iff_differentiableAt.mpr (L.differentiableAt.comp _ h)
    exact (h'.comp s
      ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs))).mdifferentiableWithinAt
  · intro i j s hi hj v w
    have hpu : A.T i j s (p i (e.chart i s) w) =
        J i j s 1 • p j (e.chart j s) (A.T i j s w) := by
      rw [hT i j s hi hj]
      simp only [smul_apply,ContinuousLinearMap.comp_apply,map_smul,
        A.cocycle j i j s hj hi hj,A.refl j s hj]
    have hs (f : ℂ →L[ℂ] E) : f v = v • f 1 := by
      rw [← map_smul,smul_eq_mul,mul_one]
    have hv : J i j s v = v * J i j s 1 := by rw [← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    change J i j s v • (b j (e.chart j s) (A.T i j s w) - p j (e.chart j s) (A.T i j s w)) =
      A.T i j s (v • (b i (e.chart i s) w - p i (e.chart i s) w)) + z.form i j s v w
    rw [hv,mul_smul,smul_sub (J i j s 1),he i j s hi hj,← hpu,map_smul,map_sub,
      hs (z.form i j s),smul_apply,smul_sub,smul_add,smul_sub]
    abel

end ComplexFiberBundle.Cohomology.SerreDuality
end
