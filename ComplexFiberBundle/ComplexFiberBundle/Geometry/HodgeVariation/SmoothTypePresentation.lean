import ComplexFiberBundle.Geometry.HodgeVariation.GroupSmoothCutoff

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Local frames expressed in a pointwise trivialization, which need not be
continuous. The changes of frame (and only these) have to be smooth. -/
structure Presentation (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) where
  U : S → Set S
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  frame : S → S → G
  smooth : ∀ i j x, x ∈ U i → x ∈ U j →
    SmoothGroupAt D H (fun y => (frame i y)⁻¹ * frame j y) x

variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {e : η}

namespace Presentation

/-- A change of pointwise trivialization acts by left multiplication.
Its expression in the two local product charts must be smooth at x. -/
def Related (P Q : Presentation D H) : Prop :=
  ∃ h : S → G, ∀ x, SmoothGroupAt D H
    (fun y => (Q.frame x y)⁻¹ * h y * P.frame x y) x

theorem related_iff (hg : ComplexSemisimple H e) (P Q : Presentation D H) :
    P.Related Q ↔ ∃ h : S → G, ∀ i j x, x ∈ P.U i → x ∈ Q.U j →
      SmoothGroupAt D H (fun y => (Q.frame j y)⁻¹ * h y * P.frame i y) x := by
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨h,fun i j x hi hj => ?_⟩
    have l := Q.smooth j x x hj (Q.mem x)
    have r := P.smooth x i x (P.mem x) hi
    apply (SmoothGroupAt.mul hg (SmoothGroupAt.mul hg l (hh x)) r).congr
    filter_upwards with y
    group
  · rintro ⟨h,hh⟩
    exact ⟨h,fun x => hh x x x (P.mem x) (Q.mem x)⟩

theorem related_equivalence (hg : ComplexSemisimple H e) :
    Equivalence (Related (D := D) (H := H)) where
  refl P := by
    refine ⟨fun _ => 1, fun x => ?_⟩
    simpa only [mul_one] using (show SmoothGroupAt D H
      (fun y => (P.frame x y)⁻¹ * P.frame x y) x from P.smooth x x x (P.mem x) (P.mem x))
  symm := by
    rintro P Q ⟨h,hh⟩
    refine ⟨fun x => (h x)⁻¹, fun x => ?_⟩
    apply (SmoothGroupAt.inv hg (hh x)).congr
    filter_upwards with y
    group
  trans := by
    rintro P Q R ⟨h,hh⟩ ⟨k,hk⟩
    refine ⟨fun x => k x * h x, fun x => ?_⟩
    apply (SmoothGroupAt.mul hg (hk x) (hh x)).congr
    filter_upwards with y
    group

def gaugeSetoid (D : Charts S (Fin 2 → ℝ) κ) (hg : ComplexSemisimple H e) :
    Setoid (Presentation D H) := ⟨Related, related_equivalence hg⟩

abbrev BundleType (D : Charts S (Fin 2 → ℝ) κ) (hg : ComplexSemisimple H e) :=
  Quotient (gaugeSetoid D hg)

def typeOf (hg : ComplexSemisimple H e) (P : Presentation D H) : BundleType D hg :=
  Quotient.mk _ P

theorem typeOf_eq_iff (hg : ComplexSemisimple H e) {P Q : Presentation D H} :
    typeOf hg P = typeOf hg Q ↔ P.Related Q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Exact conditions for using an external labeling of smooth types.
The conditions concern the list itself and are not needed when using
the intrinsic index below. -/
theorem labels_iff {Δ : Type*} (hg : ComplexSemisimple H e) (A : Δ → Presentation D H) :
    Function.Bijective (fun δ => typeOf hg (A δ)) ↔
      (∀ i j, Related (A i) (A j) → i = j) ∧
      (∀ P, ∃ i, Related (A i) P) := by
  constructor
  · rintro ⟨hi,hs⟩
    refine ⟨fun i j h => hi ((typeOf_eq_iff hg).2 h),fun P => ?_⟩
    obtain ⟨i,h⟩ := hs (typeOf hg P)
    exact ⟨i,(typeOf_eq_iff hg).1 h⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun i j h => hi i j ((typeOf_eq_iff hg).1 h),fun b => ?_⟩
    obtain ⟨i,h⟩ := hs b.out
    exact ⟨i,((typeOf_eq_iff hg).2 h).trans (Quotient.out_eq b)⟩

theorem intrinsic_labels (D : Charts S (Fin 2 → ℝ) κ) (hg : ComplexSemisimple H e) :
    (∀ i j : BundleType D hg, Related i.out j.out → i = j) ∧
    (∀ P : Presentation D H, ∃ i : BundleType D hg, Related i.out P) := by
  rw [← labels_iff hg (fun i : BundleType D hg => i.out)]
  have he : (fun i : BundleType D hg => typeOf hg i.out) = id :=
    funext fun i => Quotient.out_eq i
  rw [he]
  exact Function.bijective_id

end Presentation

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
