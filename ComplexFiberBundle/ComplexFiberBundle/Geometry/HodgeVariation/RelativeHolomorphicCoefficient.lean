import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction

noncomputable section
open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

omit [IsTopologicalGroup G] in
theorem left_mul_hol (hg : ComplexSemisimple H e) (g : G) (j k : η)
    (y : Z) (hy : y ∈ (H.c j).target) (hm : g * (H.c j).symm y ∈ (H.c k).source) :
    DifferentiableAt ℂ (fun w => H.c k (g * (H.c j).symm w)) y := by
  obtain ⟨i,hi⟩ := H.cover g
  have hd := hg.mult i j k (H.c i g) y ((H.c i).map_source hi) hy
    (by rwa [(H.c i).left_inv hi])
  have hp : DifferentiableAt ℂ (fun w : Z => (H.c i g,w)) y :=
    (differentiableAt_const _).prodMk differentiableAt_id
  simpa only [Function.comp_def,(H.c i).left_inv hi] using hd.comp y hp

variable [FiniteDimensional ℂ Z]

omit [IsTopologicalGroup G] in
/-- Finite basis evaluations detect differentiability of an
operator-valued map, including at the identity in the chosen chart. -/
private theorem adjoint_center_hol (hg : ComplexSemisimple H e) :
    DifferentiableAt ℂ (fun w => adjointAt H e ((H.c e).symm w)) (H.c e 1) := by
  let b := Module.finBasis ℂ Z
  let L : (Fin (Module.finrank ℂ Z) → Z) ≃L[ℂ] (Z →L[ℂ] Z) :=
    ((b.constr ℂ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let A := fun w => adjointAt H e ((H.c e).symm w)
  have hd : DifferentiableAt ℂ (L.symm ∘ A) (H.c e 1) := by
    apply differentiableAt_pi.mpr
    intro i
    exact hg.actionCurve_diff (b i)
  simpa only [Function.comp_def,L.apply_symm_apply] using L.differentiableAt.comp _ hd

/-- The adjoint representation is holomorphic in every group chart.
Left translation places the differentiation point at the identity. -/
theorem adjoint_hol (hg : ComplexSemisimple H e) (j : η) (y : Z)
    (hy : y ∈ (H.c j).target) :
    DifferentiableAt ℂ (fun w => adjointAt H e ((H.c j).symm w)) y := by
  let g := (H.c j).symm y
  let L := fun w => H.c e (g⁻¹ * (H.c j).symm w)
  have hm : g⁻¹ * (H.c j).symm y ∈ (H.c e).source := by
    rw [show (H.c j).symm y = g from rfl,inv_mul_cancel]
    exact hg.identityChart
  have hL : DifferentiableAt ℂ L y := hg.left_mul_hol g⁻¹ j e y hy hm
  have hc : DifferentiableAt ℂ (fun w => adjointAt H e ((H.c e).symm w)) (L y) := by
    have he : L y = H.c e 1 := by simp [L,g]
    rw [he]
    exact hg.adjoint_center_hol
  have ht : ContinuousAt (fun w => g⁻¹ * (H.c j).symm w) y :=
    continuousAt_const.mul ((H.c j).symm.continuousAt hy)
  have hd := (differentiableAt_const (adjointAt H e g)).clm_comp (hc.comp y hL)
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht.eventually ((H.c e).open_source.eventually_mem hm)] with w hw
  simp only [Function.comp_apply,L,(H.c e).left_inv hw,← hg.adjoint_product,
    mul_inv_cancel_left]

theorem adjoint_inv_hol (hg : ComplexSemisimple H e) (j : η) (y : Z)
    (hy : y ∈ (H.c j).target) :
    DifferentiableAt ℂ (fun w => adjointAt H e ((H.c j).symm w)⁻¹) y := by
  obtain ⟨k,hk⟩ := H.cover ((H.c j).symm y)⁻¹
  have hd := hg.inv j k y hy hk
  have hc := hg.adjoint_hol k _ ((H.c k).map_source hk)
  apply (hc.comp y hd).congr_of_eventuallyEq
  filter_upwards [((H.c j).symm.continuousAt hy).inv.eventually
    ((H.c k).open_source.eventually_mem hk)] with w hw
  change ((H.c j).symm w)⁻¹ ∈ (H.c k).source at hw
  simp only [Function.comp_apply,(H.c k).left_inv hw]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

variable {G Z η B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

/-- The horizontal form on a product chart. The coefficient in a frame
is transported by the inverse adjoint action of the group coordinate. -/
def relativeForm (H : Charts G Z η) (e k : η) (h : B × ℂ → Z) (q : B × ℂ × Z) :
    ℂ × Z →L[ℂ] Z :=
  (ContinuousLinearMap.fst ℂ ℂ Z).smulRight
    (adjointAt H e ((H.c k).symm q.2.2)⁻¹ (h (q.1,q.2.1)))

omit [IsTopologicalGroup G] in
theorem relativeForm_apply (H : Charts G Z η) (e k : η) (h : B × ℂ → Z)
    (q : B × ℂ × Z) (w : ℂ × Z) :
    relativeForm H e k h q w =
      w.1 • adjointAt H e ((H.c k).symm q.2.2)⁻¹ (h (q.1,q.2.1)) := rfl

theorem relativeForm_hol [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ Z] (hg : ComplexSemisimple H e)
    {k : η} {h : B × ℂ → Z} {q : B × ℂ × Z}
    (hk : q.2.2 ∈ (H.c k).target) (hh : DifferentiableAt ℂ h (q.1,q.2.1)) :
    DifferentiableAt ℂ (relativeForm H e k h) q := by
  have ha := (hg.adjoint_inv_hol k q.2.2 hk).comp (f := fun x : B × ℂ × Z => x.2.2)
    q differentiableAt_snd.snd
  have hc := hh.comp (f := fun x : B × ℂ × Z => (x.1,x.2.1)) q
    (differentiableAt_fst.prodMk differentiableAt_snd.fst)
  let L := ContinuousLinearMap.smulRightL ℂ (ℂ × Z) Z (ContinuousLinearMap.fst ℂ ℂ Z)
  exact L.differentiableAt.comp q (ha.clm_apply hc)

/-- Right multiplication in the group coordinate transforms the relative
form by the inverse adjoint representation. Only the base differential
of the tangent vector enters the formula. -/
theorem relativeForm_action (hg : ComplexSemisimple H e) {k l : η}
    {h : B × ℂ → Z} {q q' : B × ℂ × Z} {w w' : ℂ × Z} (g : G)
    (hb : q'.1 = q.1) (hz : q'.2.1 = q.2.1)
    (hr : (H.c l).symm q'.2.2 = (H.c k).symm q.2.2 * g) (hw : w'.1 = w.1) :
    relativeForm H e l h q' w' = adjointAt H e g⁻¹ (relativeForm H e k h q w) := by
  rw [relativeForm_apply,relativeForm_apply,hw,hb,hz,hr,mul_inv_rev,
    hg.adjoint_product,ContinuousLinearMap.comp_apply,map_smul]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
