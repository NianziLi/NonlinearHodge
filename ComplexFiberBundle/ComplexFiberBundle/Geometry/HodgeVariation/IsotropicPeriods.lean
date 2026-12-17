import ComplexFiberBundle.Geometry.HodgeVariation.PairingDiscs

noncomputable section

open Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
    (e : CurveFrames O J)
    {f g : ι → S → ℂ} {x y : ι → ι → ℂ}
    (disc : ∀ i, ∃ R, (e.chart i).target = Metric.ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))

/-- Compute the derivative of a difference of two local potentials,
after expressing both derivatives in the first coordinate. -/
theorem overlap_derivative {i j : ι} {s : S} (hi : s ∈ O i) (hj : s ∈ O j)
    {u v w : S → ℂ} (hu : MDifferentiableAt IC IC u s) (hv : MDifferentiableAt IC IC v s)
    (hw : MDifferentiableAt IC IC w s) (c : ℂ) :
    e.D i (fun z => v z - u z - c * w z) s 1 =
      J i j s 1 * e.D j v s 1 - e.D i u s 1 - c * e.D i w s 1 := by
  have h := e.D_change hi hj hv 1
  rw [← mul_one (J i j s 1), ← smul_eq_mul, map_smul, smul_eq_mul] at h
  rw [h]
  let t := (e.chart i).symm
  change fderiv ℂ (fun z => (v ∘ t) z - (u ∘ t) z - c * (w ∘ t) z) (e.chart i s) 1 = _
  have du := e.in_chart hi hu
  have dv := e.in_chart hi hv
  have dw := e.in_chart hi hw
  exact DFunLike.congr_fun ((dv.hasFDerivAt.sub du.hasFDerivAt).sub
    (dw.hasFDerivAt.const_smul c)).fderiv 1

theorem jump_derivative {i j : ι} {s : S} (hi : s ∈ O i) (hj : s ∈ O j)
    (hg : ∀ i, MDifferentiableOn IC IC (g i) (O i)) (hy : HasJumps O g y) :
    J i j s 1 * e.D j (g j) s 1 = e.D i (g i) s 1 := by
  have hv := (hg j).mdifferentiableAt ((O j).isOpen.mem_nhds hj)
  have h := e.D_change hi hj hv 1
  rw [← mul_one (J i j s 1), ← smul_eq_mul, map_smul, smul_eq_mul] at h
  rw [h]
  have hc := (e.chart i).continuousOn_symm.continuousAt
    ((e.chart i).open_target.mem_nhds ((e.chart i).map_source (e.mem hi)))
  have heq : g j ∘ (e.chart i).symm =ᶠ[𝓝 (e.chart i s)]
      fun z => (g i ∘ (e.chart i).symm) z + y i j := by
    have hO : (O i : Set S) ∩ O j ∈ 𝓝 ((e.chart i).symm (e.chart i s)) := by
      rw [(e.chart i).left_inv (e.mem hi)]
      exact inter_mem ((O i).isOpen.mem_nhds hi) ((O j).isOpen.mem_nhds hj)
    filter_upwards [hc hO] with z hz
    exact (sub_eq_iff_eq_add'.mp (hy i j _ hz.1 hz.2))
  exact heq.deriv_eq.trans (deriv_add_const _)

include disc conn in
/-- Integrate f dg on each coordinate disc. Its primitive changes by
the constant jump of f times g, up to a further constant. -/
theorem cupExact_hol
    (hf : ∀ i, MDifferentiableOn IC IC (f i) (O i))
    (hg : ∀ i, MDifferentiableOn IC IC (g i) (O i))
    (hx : HasJumps O f x) (hy : HasJumps O g y) : CupExact O x y := by
  have primitive (i : ι) : ∃ h : S → ℂ, MDifferentiableOn IC IC h (O i) ∧
      ∀ s ∈ O i, e.D i h s = f i s • e.D i (g i) s := by
    obtain ⟨_,hr⟩ := disc i
    apply e.exists_disc_primitive i hr (fun s => f i s • e.D i (g i) s)
    intro s hs
    exact (((hf i).mdifferentiableAt ((O i).isOpen.mem_nhds hs)).smul
      (e.hol_D hs (hg i))).mdifferentiableWithinAt
  choose h hh dh using primitive
  have jump (i j : ι) : ∃ b : ℂ, ∀ s, s ∈ O i → s ∈ O j →
      h j s - h i s - x i j * g i s = b := by
    apply e.overlap_constant i j (conn i j) (fun s => h j s - h i s - x i j * g i s)
    · intro s hi hj
      exact (((hh j).mdifferentiableAt ((O j).isOpen.mem_nhds hj)).sub
        ((hh i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))).sub
        (((hg i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)).const_smul (x i j))
    · intro s hi hj
      apply ContinuousLinearMap.ext_ring
      rw [overlap_derivative e hi hj ((hh i).mdifferentiableAt ((O i).isOpen.mem_nhds hi))
        ((hh j).mdifferentiableAt ((O j).isOpen.mem_nhds hj))
        ((hg i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)),dh i s hi,dh j s hj]
      simp only [smul_apply,smul_eq_mul,zero_apply]
      rw [mul_left_comm (J i j s 1),jump_derivative e hi hj hg hy,← hx i j s hi hj]
      ring
  choose b hb using jump
  refine ⟨b,?_⟩
  intro i j k s hi hj hk
  rw [← hb i j s hi hj, ← hb i k s hi hk, ← hb j k s hj hk,
    ← hx i j s hi hj, ← hx i k s hi hk, ← hx j k s hj hk, ← hy i j s hi hj]
  ring

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
