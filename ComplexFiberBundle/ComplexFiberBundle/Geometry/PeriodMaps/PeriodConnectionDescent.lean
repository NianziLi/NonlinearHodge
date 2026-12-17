import ComplexFiberBundle.Geometry.PeriodMaps.RankOneComparisonCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


variable {Y : Type v} [TopologicalSpace Y]
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem quotient_pull_hol (e : X ≃ₜ Y) (p : E → Torus Y) (x : E)
    (h : HolTorusAt p x) : HolTorusAt (fun y => pullTorus e (p y)) x := by
  obtain ⟨v,hv,hd⟩ := h
  refine ⟨fun y => (v y).comp (marked e).toAddMonoidHom, ?_, fun z => hd _⟩
  filter_upwards [hv] with y hy
  rw [←hy]
  rfl

theorem line_pull_hol (e : X ≃ₜ Y) (p : E → DeRham Y) (x : E)
    (h : HolLineAt p x) : HolLineAt (fun y => pullLine e (p y)) x := by
  obtain ⟨v,hv,hd⟩ := h
  refine ⟨fun y => (v y).comp (chains (cm e)), ?_, fun z => hd _⟩
  filter_upwards [hv] with y hy
  rw [←hy]
  rfl

/-- Continuous lifts of a horizontal section are horizontal. Small integral
increments vanish, first in each basis coordinate and then simultaneously. -/
theorem lattice_discrete (b : Mark X) {T : Type w} [TopologicalSpace T] (v : T → Periods X)
    (x : T) (hc : ∀ z, ContinuousAt (fun y => v y z) x)
    (hq : ∀ᶠ y in 𝓝 x, reduce (v y) = reduce (v x)) :
    ∀ᶠ y in 𝓝 x, v y = v x := by
  have hi (i : Fin b.rank) : ∀ᶠ y in 𝓝 x, v y (b.gen i) = v x (b.gen i) := by
    have ho : ∀ᶠ y in 𝓝 x, dist (v y (b.gen i)) (v x (b.gen i)) < 1 :=
      (hc _).eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos))
    filter_upwards [ho,hq] with y hy he
    obtain ⟨m,hm⟩ := (show ∃ m : Lattice X, v y = v x + integral m from Quotient.exact he)
    rw [hm,AddMonoidHom.add_apply,dist_eq_norm,add_sub_cancel_left] at hy
    change ‖(m (b.gen i) : ℂ)‖ < 1 at hy
    have hz : m (b.gen i) = 0 := by
      rw [Complex.norm_intCast] at hy
      have hu : |m (b.gen i)| < 1 := by exact_mod_cast hy
      obtain ⟨hu₁,hu₂⟩ := abs_lt.mp hu
      omega
    rw [hm,AddMonoidHom.add_apply]
    change v x (b.gen i) + (m (b.gen i) : ℂ) = _
    rw [hz,Int.cast_zero,add_zero]
  filter_upwards [Filter.eventually_all.mpr hi] with y hy
  exact b.agree hy

theorem holomorphic_translate (v : E → Periods X) (x : E) (m : Lattice X)
    (h : ∀ z, DifferentiableAt ℂ (fun y => v y z) x) :
    ∀ z, DifferentiableAt ℂ (fun y => (v y + integral m) z) x :=
  fun z => (h z).add_const _

variable {f : X → S} {s t : S}

/-- Horizontal leaf germs in product charts encode the flat connection.
Changing a local integral marking acts by a locally constant automorphism. -/
def constantAt {T : Type*} [TopologicalSpace T] {B : Type*} (p : T → B) (x : T) : Prop :=
  ∀ᶠ y in 𝓝 x, p y = p x

theorem quotient_descends (b : Mark X) {T : Type w} [TopologicalSpace T] (v : T → Periods X)
    (x : T) (hc : ∀ z, ContinuousAt (fun y => v y z) x) :
    constantAt (fun y => reduce (v y)) x ↔ constantAt v x := by
  refine ⟨lattice_discrete b v x hc,?_⟩
  intro h
  filter_upwards [h] with y hy
  exact congrArg reduce hy

theorem horizontal_lift {T : Type w} [TopologicalSpace T] (p : T → Torus X) (x : T)
    (v : Periods X) (hv : reduce v = p x) :
    constantAt p x ↔ ∃ w : T → Periods X, w x = v ∧ constantAt w x ∧
      ∀ᶠ y in 𝓝 x, reduce (w y) = p y := by
  constructor
  · intro h
    exact ⟨fun _ => v,rfl,Eventually.of_forall (fun _ => rfl),
      h.mono fun _ hy => hv.trans hy.symm⟩
  · rintro ⟨w,hw,hc,hq⟩
    filter_upwards [hc,hq] with y hy he
    rw [← he,hy,hw,hv]

theorem marking_change_hol (family : SmoothProjectiveCurves f)
    (D : ProductMark f s) (B : ProductMark f t)
    (u : E → ↥(D.U ∩ B.U)) (x : E) (cu : ContinuousAt u x)
    (p : ∀ y, Q f (u y).val)
    (h : HolTorusAt (fun y => B.quotientCoord ⟨(u y).val,(u y).property.2⟩ (p y)) x) :
    HolTorusAt (fun y => D.quotientCoord ⟨(u y).val,(u y).property.1⟩ (p y)) x := by
  let e := D.switchMap B (u x).val (u x).property
  obtain ⟨v,hv,hd⟩ := quotient_pull_hol e _ _ h
  refine ⟨v,?_,hd⟩
  have hu : ContinuousAt (fun y => (u y).val) x := continuous_subtype_val.continuousAt.comp cu
  filter_upwards [hv,hu.eventually (locally_fixed family D B _ (u x).property)] with y hy he
  rw [hy,D.quotient_change B _ (u y).property]
  apply torusCharacter_inj
  rw [torus_pull,torus_pull,he (u y).property]

theorem marking_change_horizontal (family : SmoothProjectiveCurves f)
    (D : ProductMark f s) (B : ProductMark f t)
    {T : Type w} [TopologicalSpace T]
    (u : T → ↥(D.U ∩ B.U)) (x : T) (cu : ContinuousAt u x)
    (p : ∀ y, Q f (u y).val)
    (h : constantAt (fun y => B.quotientCoord ⟨(u y).val,(u y).property.2⟩ (p y)) x) :
    constantAt (fun y => D.quotientCoord ⟨(u y).val,(u y).property.1⟩ (p y)) x := by
  have hu : ContinuousAt (fun y => (u y).val) x := continuous_subtype_val.continuousAt.comp cu
  filter_upwards [h,hu.eventually (locally_fixed family D B _ (u x).property)] with y hy he
  rw [D.quotient_change B _ (u y).property,D.quotient_change B _ (u x).property,hy]
  apply torusCharacter_inj
  rw [torus_pull,torus_pull,he (u y).property]

theorem marked_linear_horizontal (family : SmoothProjectiveCurves f)
    (D : ProductMark f s) (B : ProductMark f t)
    {T : Type w} [TopologicalSpace T]
    (u : T → ↥(D.U ∩ B.U)) (x : T) (cu : ContinuousAt u x)
    (p : ∀ y, V f (u y).val)
    (h : constantAt (fun y => B.linearCoord ⟨(u y).val,(u y).property.2⟩ (p y)) x) :
    constantAt (fun y => D.linearCoord ⟨(u y).val,(u y).property.1⟩ (p y)) x := by
  have hu : ContinuousAt (fun y => (u y).val) x := continuous_subtype_val.continuousAt.comp cu
  filter_upwards [h,hu.eventually (locally_fixed family D B _ (u x).property)] with y hy he
  rw [D.coord_change B _ (u y).property,D.coord_change B _ (u x).property,hy,he (u y).property]

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
