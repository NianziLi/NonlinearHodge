import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction
import ComplexFiberBundle.Geometry.Energy.PrincipalJetFrames
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.Energy.HiggsJets
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {G Z η V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → G} {x : V}

/-- Complex differentiability into the chosen group atlas. -/
def GroupAt (H : Charts G Z η) (f : V → G) (x : V) : Prop :=
  ContinuousAt f x ∧
    ∀ i, f x ∈ (H.c i).source → DifferentiableAt ℂ (H.c i ∘ f) x

namespace GroupAt
omit [Group G] [IsTopologicalGroup G] in
theorem const (H : Charts G Z η) (g : G) (x : V) :
    GroupAt H (fun _ => g) x :=
  ⟨continuousAt_const,fun _ _ => differentiableAt_const _⟩

omit [IsTopologicalGroup G] in
theorem of_param (hc : ComplexSemisimple H e)
    {a : V → Z} {i : η} (hd : DifferentiableAt ℂ a x)
    (hm : a x ∈ (H.c i).target) :
    GroupAt H ((H.c i).symm ∘ a) x := by
  refine ⟨((H.c i).symm.continuousAt hm).comp hd.continuousAt,?_⟩
  intro k hk
  exact (hc.complexAtlas i k _ hm hk).comp x hd

theorem mul (hf : GroupAt H f x) (hg : GroupAt H g x) (hc : ComplexSemisimple H e) :
    GroupAt H (fun y => f y * g y) x := by
  refine ⟨hf.1.mul hg.1,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  obtain ⟨j,hj⟩ := H.cover (g x)
  have hd := hc.mult i j k _ _ ((H.c i).map_source hi) ((H.c j).map_source hj) (by
    rw [(H.c i).left_inv hi,(H.c j).left_inv hj]; exact hk)
  apply (hd.comp x ((hf.2 i hi).prodMk (hg.2 j hj))).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.mem_nhds hi),
    hg.1.eventually ((H.c j).open_source.mem_nhds hj)] with y hy hy'
  simp only [Function.comp_apply,(H.c i).left_inv hy,(H.c j).left_inv hy']

theorem inv (hf : GroupAt H f x) (hc : ComplexSemisimple H e) :
    GroupAt H (fun y => (f y)⁻¹) x := by
  refine ⟨hf.1.inv,?_⟩
  intro k hk
  obtain ⟨i,hi⟩ := H.cover (f x)
  have hd := hc.inv i k _ ((H.c i).map_source hi) (by
    rw [(H.c i).left_inv hi]; exact hk)
  apply (hd.comp x (hf.2 i hi)).congr_of_eventuallyEq
  filter_upwards [hf.1.eventually ((H.c i).open_source.mem_nhds hi)] with y hy
  simp only [Function.comp_apply,(H.c i).left_inv hy]

end GroupAt

namespace ComplexSemisimple

variable [FiniteDimensional ℂ Z] {n : ℕ}

def axisChange (H : Charts G Z η) (e : η) (B : Module.Basis (Fin n) ℂ Z) :
    Z ≃ₜ Axis n where
  toFun x := B.equivFun (x - H.c e 1)
  invFun w := B.equivFun.symm w + H.c e 1
  left_inv x := by simp only [B.equivFun.symm_apply_apply,sub_add_cancel]
  right_inv w := by simp only [add_sub_cancel_right,B.equivFun.apply_symm_apply]
  continuous_toFun := B.equivFun.toContinuousLinearEquiv.continuous.comp
    (continuous_id.sub continuous_const)
  continuous_invFun := B.equivFun.toContinuousLinearEquiv.symm.continuous.add continuous_const

def axisChart (H : Charts G Z η) (e : η) (B : Module.Basis (Fin n) ℂ Z) :=
  (H.c e).transHomeomorph (axisChange H e B)

omit [IsTopologicalGroup G] in
theorem axis_center (H : Charts G Z η) (e : η) (B : Module.Basis (Fin n) ℂ Z) :
    axisChart H e B 1 = 0 := by
  change B.equivFun (H.c e 1 - H.c e 1) = 0
  rw [sub_self,map_zero]

omit [IsTopologicalGroup G] in
theorem axis_inverse (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z) :
    (axisChart H e B).symm 0 = 1 := by
  rw [← axis_center H e B]
  exact (axisChart H e B).left_inv hc.identityChart

omit [IsTopologicalGroup G] in
theorem axis_output (B : Module.Basis (Fin n) ℂ Z) (hf : GroupAt H f x)
    (hm : f x ∈ (axisChart H e B).source) :
    DifferentiableAt ℂ (axisChart H e B ∘ f) x := by
  exact (B.equivFun.toContinuousLinearEquiv.differentiableAt).comp x
    ((hf.2 e hm).sub_const (H.c e 1))

omit [IsTopologicalGroup G] in
theorem axis_input (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z)
    {a : V → Axis n} (hd : DifferentiableAt ℂ a x)
    (hm : a x ∈ (axisChart H e B).target) :
    GroupAt H ((axisChart H e B).symm ∘ a) x :=
  GroupAt.of_param hc (i := e)
    ((B.equivFun.toContinuousLinearEquiv.symm.differentiableAt.comp x hd).add_const
      (H.c e 1)) hm

theorem axis_mult (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z)
    (a b : G) :
    let C := axisChart H e B
    DifferentiableAt ℂ
      (fun w : Axis n × Axis n => C ((a * b)⁻¹ * ((a * C.symm w.1) * (b * C.symm w.2))))
      (0, 0) := by
  let C := axisChart H e B
  let o : Axis n × Axis n := (0,0)
  have ho : (0 : Axis n) ∈ C.target := by
    rw [← axis_center H e B]; exact C.map_source hc.identityChart
  have h1 := hc.axis_input B (a := Prod.fst) (x := o) differentiableAt_fst ho
  have h2 := hc.axis_input B (a := Prod.snd) (x := o) differentiableAt_snd ho
  have ha := (GroupAt.const H a o).mul h1 hc
  have hb := (GroupAt.const H b o).mul h2 hc
  apply axis_output B ((GroupAt.const H (a*b)⁻¹ o).mul (ha.mul hb hc) hc)
  simp only [Function.comp_apply,o,hc.axis_inverse,mul_one,inv_mul_cancel]
  exact hc.identityChart

theorem axis_inv (hc : ComplexSemisimple H e) (B : Module.Basis (Fin n) ℂ Z)
    (a : G) :
    let C := axisChart H e B
    DifferentiableAt ℂ (fun w => C (a * (a * C.symm w)⁻¹)) 0 := by
  let C := axisChart H e B
  have ho : (0 : Axis n) ∈ C.target := by
    rw [← axis_center H e B]; exact C.map_source hc.identityChart
  have h := hc.axis_input B (x := (0 : Axis n)) differentiableAt_id ho
  have ha := (GroupAt.const H a (0 : Axis n)).mul h hc
  apply axis_output B ((GroupAt.const H a (0 : Axis n)).mul (ha.inv hc) hc)
  simp only [Function.comp_apply,id_eq,hc.axis_inverse,mul_one,mul_inv_cancel]
  exact hc.identityChart

end ComplexSemisimple
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
