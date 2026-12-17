import ComplexFiberBundle.Geometry.HodgeVariation.VerticalLabelLift

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open Unramified JointReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y G B E Z ι κ η F : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace G] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas Y E X G ι} {c : B → κ → OpenPartialHomeomorph X ℂ}
  {H : Charts G Z η} {e : η} {N : ComplexBase B}
  {n : ℕ}
  {O : FiniteSlices (Space F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e)}
  {i : O.I} {U : Set (Coord (O.d i))}

open FamilyParam


variable {W : Type*} [NormedAddCommGroup W]

/-- Select the common curve atlas and representatives before
choosing any product coordinates or central Hitchin connection.
The formulas on the analytic level locus suffice for every later
vertical parameterization. -/
theorem vertical_label_chart [CompactSpace X]
    (hp : N.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (ho : IsOpen U) (hu : 0 ∈ U)
    (hf : families F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e N
      (openParam U ho) (fun t => O.label i t.val))
    (C : GeometricChart (fixed F A (c (O.label i 0).1) H e)) (x : C.D.Pts)
    (hx : C.c x = (O.label i 0).2)
    (cov : ∀ u : X, ∃ a, u ∈ (c (O.label i 0).1 a).source)
    (compat : ∀ a k u, u ∈ (c (O.label i 0).1 a).source → u ∈ (c (O.label i 0).1 k).source →
      DifferentiableAt ℂ (fun z => c (O.label i 0).1 k ((c (O.label i 0).1 a).symm z)) (c (O.label i 0).1 a u)) :
    let j : CurveAtlas X κ := ⟨c (O.label i 0).1,cov,compat⟩
    ∃ (l : CurveAtlas X (κ × ℂ)) (xw : Coord (O.d i) → C.D.Pts)
      (r : Coord (O.d i) → Subtype (stablePair A j.e H e F)),
      Refines j l Prod.fst ∧ xw 0 = x ∧ Tendsto xw (𝓝 0) (𝓝 x) ∧
      (∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst N w = O.baseExpression i Sigma.fst N 0 →
        O.label i w = ⟨(O.label i 0).1,C.c (xw w)⟩) ∧
      (∀ w, Quot.mk _ (r w) = (C.c (xw w)).val) ∧
      Nonempty (∀ w, FramedAtlas A l H (r w).val) := by
  intro j
  obtain ⟨f,hf₀,df,hlevel⟩ := vertical_label_lift hp ho hu hf C x hx
  obtain ⟨l,hl,hr⟩ := local_framed_refinement (j := j) C x
  have h₂ : Tendsto f (𝓝 0) (𝓝 x.val) := hf₀ ▸ df.continuousAt.tendsto
  have h₃ : Tendsto (ret x) (𝓝 x.val) (𝓝 x) := by
    simpa only [ret_val] using (ret_cont C.openD x x.property).tendsto
  let g := fun w => ret x (f w)
  have hg : Tendsto g (𝓝 0) (𝓝 x) := h₃.comp h₂
  let R := fun t => ∃ r : Subtype (stablePair A j.e H e F),
    Quot.mk _ r = (C.c t).val ∧ Nonempty (FramedAtlas A l H r.val)
  let xw := fun w => if R (g w) then g w else x
  have hw : ∀ w, R (xw w) := by
    intro w
    unfold xw
    split
    · assumption
    · exact hr.self_of_nhds
  choose r hq hu' using hw
  have eq : xw =ᶠ[𝓝 0] g :=
    (hg.eventually hr).mono fun _ h => ite_eq_left h
  refine ⟨l,xw,r,hl,?_,hg.congr' eq.symm,?_,hq,⟨fun w => Classical.choice (hu' w)⟩⟩
  · rw [eq.self_of_nhds]
    simp [g,hf₀,ret_val]
  · filter_upwards [hlevel,eq] with w h₅ h₆
    intro h₄
    rw [h₆]
    exact (h₅ h₄).2

/-- The actual vertical product has a representative on the fixed
marked curve and one common refinement of that curve. No smooth
dependence of the frames on the parameter is imposed. -/
theorem vertical_label_frames [CompactSpace X]
    (hp : N.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (ho : IsOpen U) (hu : 0 ∈ U)
    (hf : families F (X := fun _ => X) (V := fun _ => Y) (fun _ => A) c H e N
      (openParam U ho) (fun t => O.label i t.val))
    (C : GeometricChart (fixed F A (c (O.label i 0).1) H e)) (x : C.D.Pts)
    (hx : C.c x = (O.label i 0).2)
    (cov : ∀ u : X, ∃ a, u ∈ (c (O.label i 0).1 a).source)
    (compat : ∀ a k u, u ∈ (c (O.label i 0).1 a).source → u ∈ (c (O.label i 0).1 k).source →
      DifferentiableAt ℂ (fun z => c (O.label i 0).1 k ((c (O.label i 0).1 a).symm z)) (c (O.label i 0).1 a u))
    (T : Coord (N.dim (O.label i 0).1) × W → Coord (O.d i))
    (hT : T (0,0) = 0) (ht : ContinuousAt T (0,0))
    (hb : ∀ᶠ v in 𝓝 (0,0), O.baseExpression i Sigma.fst N (T v) =
      O.baseExpression i Sigma.fst N 0 + v.1) :
    let j : CurveAtlas X κ := ⟨c (O.label i 0).1,cov,compat⟩
    ∃ (l : CurveAtlas X (κ × ℂ)) (xw : W → C.D.Pts)
      (r : W → Subtype (stablePair A j.e H e F)),
      Refines j l Prod.fst ∧ xw 0 = x ∧ Tendsto xw (𝓝 0) (𝓝 x) ∧
      (∀ᶠ w in 𝓝 0, O.label i (T (0,w)) = ⟨(O.label i 0).1,C.c (xw w)⟩) ∧
      (∀ w, Quot.mk _ (r w) = (C.c (xw w)).val) ∧
      Nonempty (∀ w, FramedAtlas A l H (r w).val) := by
  intro j
  obtain ⟨l,g,r,hl,hg,hg',he,hq,⟨hr⟩⟩ := vertical_label_chart hp ho hu hf C x hx cov compat
  have h0 : Tendsto (fun w : W => ((0 : Coord (N.dim (O.label i 0).1)),w)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h₁ : Tendsto (fun w => T (0,w)) (𝓝 0) (𝓝 0) := (hT ▸ ht.tendsto).comp h0
  refine ⟨l,fun w => g (T (0,w)),fun w => r (T (0,w)),hl,(congrArg g hT).trans hg,
    hg'.comp h₁,?_,fun _ => hq _,⟨fun _ => hr _⟩⟩
  filter_upwards [h0.eventually hb,h₁.eventually he] with w h h'
  exact h' (h.trans (add_zero _))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
