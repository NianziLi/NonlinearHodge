import ComplexFiberBundle.Geometry.HodgeVariation.RelativeClassMap
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}

namespace DifferentialModuli

open DifferentialAtlas

variable {A : SmoothProjectiveCurves f}

abbrev Object (L : ComplexLieChart e) (C : CurveCoordinates A) (s : S) :=
  { D : DifferentialAtlas e (pointSurface C s) // D.Irreducible L }

variable {L : ComplexLieChart e} {C : CurveCoordinates A} {s : S}

def germ (D : Object L C s) : Connection (LieCharts.ofComplex e L) (CurveFiber f s) :=
  (Classical.choice (solvable L D.val)).fiber L D.property origin

/-- Isomorphisms of holomorphic principal bundles preserving the
relative connection, tested on horizontal tangent vectors. -/
def Isom (D E : Object L C s) : Prop :=
  ∃ v : pointIncidence f s → G, DifferentialAtlas.Gauge D.val E.val v

private def fiberEquiv (f : X → S) (s : S) : CurveFiber f s ≃ₜ pointIncidence f s where
  toFun := place f pointParam (fun _ => s) origin
  invFun := fiberPoint f pointParam (fun _ => s)
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (funext fun i : Fin 0 => Fin.elim0 i)) rfl
  continuous_toFun := place_continuous origin
  continuous_invFun := continuous_subtype_val.snd.subtype_mk (fun x => x.property)

theorem isom_iff (D E : Object L C s) :
    Isom D E ↔ DeRhamCharts.Gauge _ _ (germ D) (germ E) := by
  let H := Classical.choice (solvable L D.val)
  let K := Classical.choice (solvable L E.val)
  let j := fiberEquiv f s
  have hH (x y : CurveFiber f s) :
      H.sectionAt (j x) (j y) = (germ D).val x y * H.sectionAt (j x) (j x) :=
    (inv_mul_cancel_right _ _).symm
  have hK (x y : CurveFiber f s) :
      K.sectionAt (j x) (j y) = (germ E).val x y * K.sectionAt (j x) (j x) :=
    (inv_mul_cancel_right _ _).symm
  unfold Isom
  simp_rw [gauge_iff L H K]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun x => v (j x),fun x => ?_⟩
    obtain ⟨k,_,hk⟩ := hv (j x)
    have h₀ : v (j x) * H.sectionAt (j x) (j x) =
        K.sectionAt (j x) (j x) * k origin.val := hk.self_of_nhds
    filter_upwards [j.continuous.continuousAt.eventually hk] with y hy
    change v (j y) * H.sectionAt (j x) (j y) = K.sectionAt (j x) (j y) * k origin.val at hy
    rw [hH,hK,mul_assoc,← h₀,← mul_assoc,← mul_assoc] at hy
    exact mul_right_cancel hy
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v (j.symm i),?_⟩
    intro i
    obtain ⟨x,rfl⟩ := j.surjective i
    let k := (K.sectionAt (j x) (j x))⁻¹ * (v x * H.sectionAt (j x) (j x))
    have he : K.sectionAt (j x) (j x) * k = v x * H.sectionAt (j x) (j x) :=
      mul_inv_cancel_left _ _
    refine ⟨fun _ => k,(lieNear_ofComplex_iff L _ _).mpr (HolomorphicGroupLift.const L _ _),?_⟩
    have hc : Tendsto j.symm (𝓝 (j x)) (𝓝 x) := by
      simpa only [ContinuousAt,j.symm_apply_apply] using
        (j.symm.continuous.continuousAt : ContinuousAt j.symm (j x))
    filter_upwards [hc.eventually (hv x)] with w hw
    obtain ⟨y,rfl⟩ := j.surjective w
    rw [j.symm_apply_apply] at hw
    rw [j.symm_apply_apply,hH,hK,← mul_assoc,hw,mul_assoc,mul_assoc,he]

omit [IsTopologicalGroup G] in
private theorem gauge_of_eq {Y : Type*} [TopologicalSpace Y] {M : LieCharts G}
    (a b : Connection M Y)
    (h : Quot.mk (DeRhamCharts.Gauge M Y) a = Quot.mk _ b) :
    DeRhamCharts.Gauge M Y a b := by
  let S : Setoid (Connection M Y) := {
    r := DeRhamCharts.Gauge M Y
    iseqv := {
      refl := fun a => ⟨fun _ => 1,fun x => Eventually.of_forall (fun y =>
        (one_mul (a.val x y)).trans (mul_one _).symm)⟩
      symm := by
        rintro a b ⟨v,hv⟩
        refine ⟨fun x => (v x)⁻¹,fun x => ?_⟩
        filter_upwards [hv x] with y hy
        exact inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc,hy,mul_inv_cancel_right])
      trans := by
        rintro a b c ⟨v,hv⟩ ⟨w,hw⟩
        refine ⟨fun x => w x * v x,fun x => ?_⟩
        filter_upwards [hv x,hw x] with y hy hy'
        rw [mul_assoc,hy,← mul_assoc,hy',mul_assoc] } }
  exact @Quotient.exact _ S a b h

abbrev Fiber (L : ComplexLieChart e) (C : CurveCoordinates A) (s : S) :=
  Quot (Isom (L := L) (C := C) (s := s))

def transportClass (q : Fiber L C s) : FlatClass (LieCharts.ofComplex e L) (CurveFiber f s) :=
  Quot.lift (fun D : Object L C s => Quot.mk _ (germ D))
    (fun D E h => Quot.sound ((isom_iff D E).mp h)) q

theorem transportClass_bijective (L : ComplexLieChart e) (C : CurveCoordinates A) (s : S) :
    Function.Bijective (transportClass (L := L) (C := C) (s := s)) := by
  constructor
  · intro a b
    refine Quot.inductionOn a fun D => Quot.inductionOn b fun E => ?_
    intro h
    exact Quot.sound ((isom_iff D E).mpr (gauge_of_eq (germ D) (germ E) h))
  · intro q
    have h := families_const (LieCharts.ofComplex e L) A pointParam ⟨s,q⟩
    rw [← differentialFamilies_eq L C] at h
    obtain ⟨_,D,hirr,he⟩ := h
    exact ⟨Quot.mk _ (⟨D,hirr⟩ : Object L C s),congrFun he origin⟩

def fiberEquivalence (L : ComplexLieChart e) (C : CurveCoordinates A) (s : S) :
    Fiber L C s ≃ FlatClass (LieCharts.ofComplex e L) (CurveFiber f s) :=
  Equiv.ofBijective transportClass (transportClass_bijective L C s)

abbrev Space (L : ComplexLieChart e) (C : CurveCoordinates A) := Σ s : S, Fiber L C s

def comparison (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Space L C ≃ Moduli (LieCharts.ofComplex e L) f :=
  Equiv.sigmaCongrRight (fiberEquivalence L C)

/-- A family of isomorphism classes is classified by an actual relative
differential connection when its values are the isomorphism classes of
the restrictions of that connection to the individual curves. -/
def Classifying (L : ComplexLieChart e) (C : CurveCoordinates A) : Plots (Space L C) :=
  fun P q => ∃ hb : BasePlot A P (fun t => (q t).1),
    ∃ D : DifferentialAtlas e (surface C hb), ∃ h : D.Irreducible L, ∀ t,
      Quot.mk Isom (⟨D.restrict t,irreducible_restrict L h t⟩ : Object L C (q t).1) =
        (q t).2

theorem classifying_iff (L : ComplexLieChart e) (C : CurveCoordinates A)
    (P : Parameter) (q : P.Pts → Space L C) :
    Classifying L C P q ↔ DifferentialFamilies L C P (fun t => comparison L C (q t)) := by
  constructor
  · rintro ⟨hb,D,h,he⟩
    refine ⟨hb,D,h,?_⟩
    funext t
    exact (classOf_restrict L h t).symm.trans
      (congrArg (fiberEquivalence L C (q t).1) (he t))
  · rintro ⟨hb,D,h,he⟩
    refine ⟨hb,D,h,fun t => (fiberEquivalence L C (q t).1).injective ?_⟩
    exact (classOf_restrict L h t).trans (congrFun he t)

theorem classifying_stable (L : ComplexLieChart e) (C : CurveCoordinates A) :
    ParamStable (Classifying L C) := by
  intro P Q q k h hk
  rw [classifying_iff,differentialFamilies_eq] at h ⊢
  exact families_stable _ A P Q _ k h hk

theorem comparison_hol (L : ComplexLieChart e) (C : CurveCoordinates A)
    (P : Parameter) (q : P.Pts → Space L C) (hq : Saturated (Classifying L C) P q) :
    AnalyticPlots (LieCharts.ofComplex e L) A P (fun t => comparison L C (q t)) := by
  rw [← differentialSaturated_eq L C]
  exact hq.mapWith (fun _ => comparison L C)
    (fun D _ _ a ha => (classifying_iff L C D a).mp ha)

theorem comparison_inv_hol (L : ComplexLieChart e) (C : CurveCoordinates A)
    (P : Parameter) (q : P.Pts → Moduli (LieCharts.ofComplex e L) f)
    (hq : AnalyticPlots (LieCharts.ofComplex e L) A P q) :
    Saturated (Classifying L C) P (fun t => (comparison L C).symm (q t)) := by
  rw [← differentialSaturated_eq L C] at hq
  apply hq.mapWith (fun _ => (comparison L C).symm)
  intro D _ _ a ha
  rw [classifying_iff]
  simpa only [Equiv.apply_symm_apply] using ha

/-- The smooth locus consists of the open coordinate domains for the
geometric quotient of the differential classifying families. -/
def Smooth (L : ComplexLieChart e) (C : CurveCoordinates A) (z : Space L C) : Prop :=
  ∃ B : GeometricChart (Classifying L C), z ∈ range B.c

theorem smooth_iff (L : ComplexLieChart e) (C : CurveCoordinates A) (z : Space L C) :
    Smooth L C z ↔ RegularPoint (AnalyticPlots (LieCharts.ofComplex e L) A)
      (comparison L C z) := by
  rw [Smooth,geometricChart_iff_regular (classifying_stable L C)]
  constructor
  · exact RegularPoint.transfer (comparison L C) (comparison_hol L C) (comparison_inv_hol L C)
  · intro h
    simpa only [Equiv.symm_apply_apply] using RegularPoint.transfer
      (comparison L C).symm (comparison_inv_hol L C) (comparison_hol L C) h

abbrev SmoothPart (L : ComplexLieChart e) (C : CurveCoordinates A) :=
  Subtype (Smooth L C)

def smoothEquiv (L : ComplexLieChart e) (C : CurveCoordinates A) :
    SmoothPart L C ≃ DeRham (LieCharts.ofComplex e L) A :=
  (comparison L C).subtypeEquiv (smooth_iff L C)

theorem smoothEquiv_hol (L : ComplexLieChart e) (C : CurveCoordinates A)
    (P : Parameter) (q : P.Pts → SmoothPart L C)
    (h : ChartPlot (Classifying L C) P (fun t => (q t).val)) :
    AnalyticPlots (LieCharts.ofComplex e L) A P (fun t => (smoothEquiv L C (q t)).val) :=
  comparison_hol L C P _ h.saturated

theorem smoothEquiv_inv_hol (L : ComplexLieChart e) (C : CurveCoordinates A)
    (P : Parameter) (q : P.Pts → DeRham (LieCharts.ofComplex e L) A)
    (h : AnalyticPlots (LieCharts.ofComplex e L) A P (fun t => (q t).val)) :
    ChartPlot (Classifying L C) P (fun t => ((smoothEquiv L C).symm (q t)).val) := by
  apply ChartPlot.of_saturated (classifying_stable L C) (comparison_inv_hol L C P _ h)
  intro t
  exact (geometricChart_iff_regular (classifying_stable L C) _).mp
    ((smoothEquiv L C).symm (q t)).property


/-- Descent for the differential moduli problem itself. A holomorphic
operation, natural under change of parameters, descends uniquely.
No auxiliary quotient space or comparison theorem is assumed. -/
theorem quotient_descent (L : ComplexLieChart e) (C : CurveCoordinates A) :
    Descent.Corepresents (Classifying L C) (Saturated (Classifying L C)) ∧
    Descent.ReducedSpace (inducedPlots (Saturated (Classifying L C))
      (fun z : SmoothPart L C => z.val)) := by
  have hr := classifying_stable L C
  have hc : Descent.Constants (Classifying L C) := by
    intro P z
    rw [classifying_iff,differentialFamilies_eq]
    exact families_const _ A P (comparison L C z)
  refine ⟨Descent.effective hr hc,?_⟩
  have he : Smooth L C = RegularPoint (Saturated (Classifying L C)) :=
    funext fun z => propext (geometricChart_iff_regular hr z)
  unfold SmoothPart
  rw [he]
  exact Descent.regular_locus_reduced _

end DifferentialModuli

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
