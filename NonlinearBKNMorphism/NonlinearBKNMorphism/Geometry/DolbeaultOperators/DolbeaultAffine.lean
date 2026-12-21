import NonlinearBKNMorphism.Geometry.DolbeaultOperators.GlobalDolbeaultOperator

/-! # The affine space of smooth Dolbeault operators (Lemma 2.4) -/

noncomputable section
open scoped ContDiff
namespace NonlinearHodge.PaperGeometry.ComplexConnections

universe u v
variable {X : Type u} [TopologicalSpace X]
    {E B : X → Type v} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    (df : (x : X) → E x →ₗ[ℂ] B x)
    {T U V I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]


variable {df} (F : RelativeFrames df T U V I)

abbrev VerticalShift := (x : X) → Conj (B x) →ₗ[ℂ] LinearMap.ker (df x)

def RelativeFrames.ShiftSmooth (s : VerticalShift (df := df)) : Prop :=
  ∀ i, ∃ g : T × U → U × V,
    ContDiffOn ℝ ∞ g ((F.chart i).target ×ˢ Set.univ) ∧
    ∀ (x : (F.chart i).source) (b : B x.val),
      (F.tangent i x) ((s x.val (toConj b)).val) = g (F.chart i x, F.base i x b)

variable (d : (x : X) → DolbeaultOperator (df x))

/-- Difference of two quotient splittings as a vertical-valued form. -/
def operatorDifference (e : (x : X) → DolbeaultOperator (df x)) : VerticalShift (df := df) :=
  fun x => (((LinearMap.fst ℂ (E x) (Conj (B x))).comp ((e x).val - (d x).val)).codRestrict _
    (fun v => by
      change df x (((e x).val v).1 - ((d x).val v).1) = 0
      rw [map_sub, (e x).property.1, (d x).property.1, sub_zero]))

def translateOperator (s : VerticalShift (df := df)) (x : X) : DolbeaultOperator (df x) :=
  ⟨(d x).val + (LinearMap.inl ℂ (E x) (Conj (B x))).comp
    ((LinearMap.ker (df x)).subtype.comp (s x)),
    fun v => by
      change df x (((d x).val v).1 + (s x v).val) = 0
      rw [map_add, (d x).property.1, (s x v).property, zero_add],
    fun v => by change ((d x).val v).2 + 0 = v; rw [add_zero, (d x).property.2]⟩

theorem RelativeFrames.shiftSmooth_difference (e : (x : X) → DolbeaultOperator (df x))
    (hd : F.OperatorSmooth d) (he : F.OperatorSmooth e) : F.ShiftSmooth (operatorDifference d e) := by
  intro i
  obtain ⟨g, hg, eg⟩ := hd i
  obtain ⟨h, hh, eh⟩ := he i
  refine ⟨h - g, hh.sub hg, ?_⟩
  intro x b
  exact ((F.tangent i x).map_sub _ _).trans (congrArg₂ HSub.hSub (eh x b) (eg x b))

theorem RelativeFrames.operatorSmooth_translate (s : VerticalShift (df := df))
    (hd : F.OperatorSmooth d) (hs : F.ShiftSmooth s) : F.OperatorSmooth (translateOperator d s) := by
  intro i
  obtain ⟨g, hg, eg⟩ := hd i
  obtain ⟨h, hh, eh⟩ := hs i
  refine ⟨g + h, hg.add hh, ?_⟩
  intro x b
  exact ((F.tangent i x).map_add _ _).trans (congrArg₂ HAdd.hAdd (eg x b) (eh x b))

/-- Every choice of smooth reference operator identifies all smooth
operators with the smooth global vertical-valued antilinear forms. -/
def RelativeFrames.affineCoordinates (hd : F.OperatorSmooth d) :
    {e // F.OperatorSmooth e} ≃ {s // F.ShiftSmooth s} where
  toFun e := ⟨operatorDifference d e.val, F.shiftSmooth_difference d e.val hd e.property⟩
  invFun s := ⟨translateOperator d s.val, F.operatorSmooth_translate d s.val hd s.property⟩
  left_inv e := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change ((d x).val v).1 + (((e.val x).val v).1 - ((d x).val v).1) = _
      abel
    · change ((d x).val v).2 + 0 = ((e.val x).val v).2
      rw [add_zero, (d x).property.2, (e.val x).property.2]
  right_inv s := by
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((d x).val v).1 + _ - ((d x).val v).1 = _
    abel

theorem RelativeFrames.canonicalOperatorSmooth :
    F.OperatorSmooth (fun x => canonicalDolbeault (df x)) := by
  intro i
  exact ⟨0, contDiffOn_const, fun x _ => (F.tangent i x).map_zero⟩

end NonlinearHodge.PaperGeometry.ComplexConnections
