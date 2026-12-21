import NonlinearBKNMorphism.Geometry.Correspondence.ChernShiftForms

/-!
# The coefficient shift of Remark 4.12

In the prescribed real space the metric conjugate of p + i q is
-p + i q. Thus the new Chern coefficient has real increment -p and
imaginary increment -q. Both shifted and unshifted forms are smooth.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson
open Filter
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift

universe u

variable {X S Y : ComplexManifold.{u}} {f : X.carrier → S.carrier}

variable {K : SymmetrySpace Y} {U : Set S.carrier}
  {b c t tc : FieldForm S Y} {r j p q : ModelForm S K.model}

theorem conjugate_shift {B C T Tc : FieldOn Y}
    (hb : Conjugates K B C) (ht : Conjugates K T Tc) :
    Conjugates K (B - Tc) (C - T) := by
  obtain ⟨r,hr,j,hj,rfl,rfl⟩ := hb
  obtain ⟨p,hp,q,hq,rfl,rfl⟩ := ht
  have hq' : -q ∈ K.fields := by simpa only [zero_sub] using K.sub_mem K.zero_mem hq
  refine ⟨r-p,K.sub_mem hr hp,j-(-q),K.sub_mem hj hq',?_,?_⟩ <;>
    rw [sub_neg_eq_add,smul_add] <;> abel

theorem chern_shift {B C T Tc D : FieldOn Y}
    (hb : Conjugates K B C) (ht : Conjugates K T Tc)
    (hd : Conjugates K (B - Tc) D) : D = C - T :=
  conjugate_unique K hd (conjugate_shift hb ht)

theorem adapted_shift (hb : AdaptedOn S Y K U (-Complex.I) b c r j)
    (ht : AdaptedOn S Y K U Complex.I t tc p q) :
    AdaptedOn S Y K U (-Complex.I) (b - tc) (c - t) (r - p) (j + q) := by
  refine ⟨type_sub hb.form ht.conjugateForm,type_sub hb.conjugateForm ?_,
    model_sub hb.realSmooth ht.realSmooth,model_add hb.imaginarySmooth ht.imaginarySmooth,?_⟩
  · rw [neg_neg]
    exact ht.form
  · intro s hs v
    obtain ⟨hb,hc⟩ := hb.coefficients s hs v
    obtain ⟨ht,hu⟩ := ht.coefficients s hs v
    simp only [Pi.sub_apply,Pi.add_apply,hb,hc,ht,hu,realize_sub,K.realize_add,smul_add]
    constructor <;> abel

theorem adapted_unshift (hb : AdaptedOn S Y K U (-Complex.I) b c r j)
    (ht : AdaptedOn S Y K U Complex.I t tc p q) :
    AdaptedOn S Y K U (-Complex.I) (b + tc) (c + t) (r + p) (j - q) := by
  refine ⟨type_add hb.form ht.conjugateForm,type_add hb.conjugateForm ?_,
    model_add hb.realSmooth ht.realSmooth,model_sub hb.imaginarySmooth ht.imaginarySmooth,?_⟩
  · rw [neg_neg]
    exact ht.form
  · intro s hs v
    obtain ⟨hb,hc⟩ := hb.coefficients s hs v
    obtain ⟨ht,hu⟩ := ht.coefficients s hs v
    simp only [Pi.sub_apply,Pi.add_apply,hb,hc,ht,hu,realize_sub,K.realize_add,smul_sub]
    constructor <;> abel

/-- The two components of the conjugate Higgs field in the real bundle. -/
theorem conjugate_components (ht : AdaptedOn S Y K U Complex.I t tc p q)
    (s : S.carrier) (hs : s ∈ U) (v : S.model) :
    -tc s v = -K.realize (p s v) + Complex.I • K.realize (q s v) ∧
    -K.realize (p s v) - Complex.I • K.realize (q s v) = -t s v := by
  obtain ⟨ha,hb⟩ := ht.coefficients s hs v
  rw [ha,hb]
  constructor <;> abel

end NonlinearBKNMorphism.HarmonicMetric.ChernShift
