import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsClassQuadratic
import ComplexFiberBundle.Geometry.HodgeVariation.FrameReading

noncomputable section
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open Marked

set_option maxHeartbeats 2400000

variable {P E S G ι κ κ₀ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ₀} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {i k : κ} {x : S} {σ τ : ℂ → P}
    {v : FixedTensor ι E Z} {a b : Z} {p : P} {g g₁ g₂ : G}

/-- Comparison at two points of the same principal fiber. Reparametrizing
the second frame introduces the Jacobian of the curve transition, while
the change of principal frame gives the inverse adjoint action. -/
theorem compare_frame_form (h : Principal A D H) (hg : ComplexSemisimple H e)
    (hp : fixedPair A H e F v)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
    (ui : FrameGerm A (j.e i) v σ (j.e i x) a)
    (uk : FrameGerm A (j.e k) v τ (j.e k x) b)
    (h₁ : p = A.R g₁ (σ (j.e i x))) (h₂ : A.R g p = A.R g₂ (τ (j.e k x))) (w : ℂ) :
    ((j.jac i k x * w) • adjointAt H e g₂⁻¹ b) =
      adjointAt H e g⁻¹ (w • adjointAt H e g₁⁻¹ a) := by
  have ut := uk.reparam (j := j) hi hk
  have he : A.R (g₁ * g * g₂⁻¹) (σ (j.e i x)) =
      (τ ∘ (j.e k ∘ (j.e i).symm)) (j.e i x) := by
    simp only [Function.comp_apply,(j.e i).left_inv hi]
    rw [← h.act,← h.act,← h₁,h₂,h.act,mul_inv_cancel,h.unit]
  have eq := congrArg (adjointAt H e g₂⁻¹) (ui.adjoint h hg hp ut he)
  rw [map_smul,← ContinuousLinearMap.comp_apply,← hg.adjoint_product,mul_inv_rev,
    inv_inv,inv_mul_cancel_left,mul_inv_rev,hg.adjoint_product,ContinuousLinearMap.comp_apply] at eq
  rw [mul_comm (j.jac i k x),mul_smul,eq,map_smul]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection
open BundleTypes Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}
    {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}

private def surfaceAtlas (hc : Marking T D c) (hs : CurveHol T c) (t₀ t : T.Pts) :
    CurveAtlas S α where
  e := c t
  cover := hc.cover t
  compatible i j x hi hj := by
    have h : DifferentiableAt ℂ (fun z : ℂ => (t.val,z)) (c t i x) :=
      (differentiableAt_const _).prodMk differentiableAt_id
    simpa only [Function.comp_def,curveTransition,ret_val] using
      (hs t₀ t i j x hi hj).comp (c t i x) h

omit [Group G] in
private theorem germ_on_slice (hf : familyIn (D := T) (X := fun _ => S) A c H u fr)
    (t : T.Pts) (i : α) (v : Loc T) (z : ℂ) (hz : (z,t) ∈ fr.domain i v) :
    FrameGerm (A t) (c t i) (u t) (fr.lift i v t) z (fr.coeff i v (z,t)) := by
  refine ⟨(hf.2.1 i v (z,t) hz).1,?_⟩
  have hs : ContinuousAt (fun y : ℂ => (y,t)) z := continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hs.eventually ((hf.1 i v).1.eventually_mem hz)] with y hy
  exact (hf.2.1 i v (y,t) hy).1.2.1

variable [IsTopologicalGroup G] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- In any two product coordinates of the same family, the actual relative
forms differ by precisely the adjoint action of right translation. -/
theorem Reads.form {X : FrameSelection T A D H c fr t₀} {i j : S} {k m : η}
    {q q' : ModelPoint T Z} {p : V t₀} {g : G}
    (a : X.Reads i k q p) (b : X.Reads j m q' ((A t₀).R g p)) (he : q'.1 = q.1)
    (hg : ComplexSemisimple H e) (hp : ∀ t, fixedPair (A t) H e F (u t))
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hc : Marking T D c) (hs : CurveHol T c) (w w' : ℂ × Z)
    (hw : w'.1 = deriv (fun z => curveTransition t₀ c (X.J i) (X.J j) (q.1,z)) q.2.1 * w.1) :
    relativeForm H e m (fun y : Coord T.dim × ℂ =>
      fr.coeff (X.J j) (X.z j) (y.2,ret t₀ y.1)) q' w' =
    adjointAt H e g⁻¹ (relativeForm H e k (fun y : Coord T.dim × ℂ =>
      fr.coeff (X.J i) (X.z i) (y.2,ret t₀ y.1)) q w) := by
  rcases q' with ⟨d,z,y⟩
  change d = q.1 at he
  subst d
  let t := ret t₀ q.1
  let x := (A t₀).π p
  let J := surfaceAtlas hc hs t₀ t
  have hi : x ∈ (J.e (X.J i)).source := a.source
  have hj : x ∈ (J.e (X.J j)).source := (a.change b rfl).1
  have ei : q.2.1 = J.e (X.J i) x := a.coord
  have ej : z = J.e (X.J j) x := by
    have hπ : x = (A t₀).π ((A t₀).R g p) := ((A t₀).fibers p _).2 ⟨g,rfl⟩
    rw [hπ]
    exact b.coord
  have ui : FrameGerm (A t) (J.e (X.J i)) (u t) (fr.lift (X.J i) (X.z i) t)
      (J.e (X.J i) x) (fr.coeff (X.J i) (X.z i) (q.2.1,t)) := by
    rw [← ei]
    exact germ_on_slice hf t _ _ _ a.frame
  have uj : FrameGerm (A t) (J.e (X.J j)) (u t) (fr.lift (X.J j) (X.z j) t)
      (J.e (X.J j) x) (fr.coeff (X.J j) (X.z j) (z,t)) := by
    rw [← ej]
    exact germ_on_slice hf t _ _ _ b.frame
  let r := X.Y.R.f t a.near p
  have h₁ : r = (A t).R ((H.c k).symm q.2.2)
      (fr.lift (X.J i) (X.z i) t (J.e (X.J i) x)) := by
    rw [← ei]
    exact a.value
  have h₂ : (A t).R g r = (A t).R ((H.c m).symm y)
      (fr.lift (X.J j) (X.z j) t (J.e (X.J j) x)) := by
    rw [← ej]
    exact (X.Y.R.equivariant t a.near p g).symm.trans b.value
  have hjac : deriv (fun z => curveTransition t₀ c (X.J i) (X.J j) (q.1,z)) q.2.1 =
      J.jac (X.J i) (X.J j) x := by rw [ei]; rfl
  rw [relativeForm_apply,relativeForm_apply,hw,hjac]
  exact compare_frame_form (j := J) (X.Y.pr t) hg (hp t) hi hj ui uj h₁ h₂ w.1

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.FrameSelection
end
