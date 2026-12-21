import NonlinearBKNMorphism.Geometry.Products.Pullback

/-!
# Curvature of a product in bundle coordinates

Here E and F are the two vertical chart spaces. The order of the
coordinates in a chart of the fiber product is (base, first, second).
-/
noncomputable section

namespace NonlinearBKNMorphism.Products

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

universe u

variable {B E F : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- A pair of split vertical fields. -/
def split (a : B × E → E) (b : B × F → F) (y : B × E × F) :=
  (a (y.1,y.2.1), b (y.1,y.2.2))

private theorem delta_pair {a : B → E} {b : B → F} {x : B}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (p : Bool) (v : B) :
    delta p (fun y => (a y,b y)) x v = (delta p a x v,delta p b x v) := by
  unfold delta
  rw [(ha.hasFDerivAt.prodMk hb.hasFDerivAt).fderiv]
  cases p <;> rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem field_derivative {a : E → E} {b : F → F} {e : E} {f : F}
    (ha : DifferentiableAt ℂ a e) (hb : DifferentiableAt ℂ b f) (v : E) (w : F) :
    fderiv ℂ (fun y : E × F => (a y.1,b y.2)) (e,f) (v,w) =
      (fderiv ℂ a e v, fderiv ℂ b f w) := by
  have h := (ha.hasFDerivAt.comp (f := Prod.fst) (e,f) hasFDerivAt_fst).prodMk
    (hb.hasFDerivAt.comp (f := Prod.snd) (e,f) hasFDerivAt_snd)
  simp only [Function.comp_apply] at h
  rw [h.fderiv]
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The bracket of split holomorphic fields is computed in the two factors. -/
theorem split_bracket {a c : E → E} {b d : F → F} {e : E} {f : F}
    (ha : DifferentiableAt ℂ a e) (hc : DifferentiableAt ℂ c e)
    (hb : DifferentiableAt ℂ b f) (hd : DifferentiableAt ℂ d f) :
    fieldBracket (fun y : E × F => (a y.1,b y.2))
      (fun y : E × F => (c y.1,d y.2)) (e,f) = (fieldBracket a c e, fieldBracket b d f) := by
  unfold fieldBracket
  rw [field_derivative hc hd, field_derivative ha hb]
  rfl

def Good (a : B × E → E) (x : B) (e : E) : Prop :=
  DifferentiableAt ℝ (fun t => a (t,e)) x ∧ DifferentiableAt ℂ (fun y => a (x,y)) e

omit [NormedSpace ℂ B] in
theorem split_relative {a : B × E → E} {b : B × F → F} {e : E} {f : F} {x : B}
    (ha : Good a x e) (hb : Good b x f) :
    Good (split a b) x (e,f) :=
  ⟨ha.1.prodMk hb.1, (ha.2.comp (f := Prod.fst) (e,f) differentiableAt_fst).prodMk
    (hb.2.comp (f := Prod.snd) (e,f) differentiableAt_snd)⟩

variable {a c : B × E → E} {b d : B × F → F} {e : E} {f : F} {x : B}

/-- Lemma 6.2 for all type combinations, with independently varying
base and vertical coefficients. -/
theorem split_curvature (ha : Good a x e) (hc : Good c x e)
    (hb : Good b x f) (hd : Good d x f) (p q : Bool) (v w : B) :
    chartCurvature p q (split a b) (split c d) (x,e,f) v w =
      (chartCurvature p q a c (x,e) v w, chartCurvature p q b d (x,f) v w) := by
  unfold chartCurvature split
  rw [delta_pair hc.1 hd.1, delta_pair ha.1 hb.1, split_bracket ha.2 hc.2 hb.2 hd.2]
  rfl

theorem split_mixed (ha : Good a x e) (hc : Good c x e)
    (hb : Good b x f) (hd : Good d x f) (w : B) :
    mixedPseudo (split a b) (split c d) (x,e,f) w =
      (mixedPseudo a c (x,e) w, mixedPseudo b d (x,f) w) := by
  unfold mixedPseudo split
  rw [delta_pair hc.1 hd.1, split_bracket ha.2 hc.2 hb.2 hd.2]
  rfl

namespace Coefficients

variable (D : Coefficients B E) (G : Coefficients B F)

def prod (D : Coefficients B E) (G : Coefficients B F) : Coefficients B (E × F) where
  total p y := (D.total p (y.1,y.2.1)).prod (G.total p (y.1,y.2.2))
  dbar y := (D.dbar (y.1,y.2.1)).prod (G.dbar (y.1,y.2.2))
  theta y := (D.theta (y.1,y.2.1)).prod (G.theta (y.1,y.2.2))

def SmoothSlots (x : B) (e : E) : Prop :=
  (∀ p v, Good (fun y => D.total p y v) x e) ∧
  (∀ v, Good (fun y => D.dbar y v) x e) ∧
  (∀ v, Good (fun y => D.theta y v) x e)

omit [NormedSpace ℂ B] in
theorem product_slots (hd : D.SmoothSlots x e) (hg : G.SmoothSlots x f) :
    (D.prod G).SmoothSlots x (e,f) :=
  ⟨fun p v => split_relative (hd.1 p v) (hg.1 p v),
   fun v => split_relative (hd.2.1 v) (hg.2.1 v),
   fun v => split_relative (hd.2.2 v) (hg.2.2 v)⟩

theorem product_tensors (hd : D.SmoothSlots x e) (hg : G.SmoothSlots x f) (v w : B) :
    (D.prod G).tensors x (e,f) v w =
      (fun p q => ((D.tensors x e v w).1 p q, (G.tensors x f v w).1 p q),
       ((D.tensors x e v w).2.1, (G.tensors x f v w).2.1),
       ((D.tensors x e v w).2.2.1, (G.tensors x f v w).2.2.1),
       ((D.tensors x e v w).2.2.2, (G.tensors x f v w).2.2.2)) := by
  obtain ⟨ht,hb,ha⟩ := hd
  obtain ⟨hu,hc,hz⟩ := hg
  refine Prod.ext (funext fun p => funext fun q => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact split_curvature (ht p v) (ht q w) (hu p v) (hu q w) p q v w
  · exact split_curvature (hb v) (hb w) (hc v) (hc w) false false v w
  · exact split_mixed (hb w) (ha v) (hc w) (hz v) w
  · exact split_bracket (ha v).2 (ha w).2 (hz v).2 (hz w).2

/-- Product harmonicity, including the pure-type equations, in every
adapted chart where the two sets of coefficients are defined. -/
theorem product_harmonic (hd : ∀ x e, D.SmoothSlots x e) (hg : ∀ x f, G.SmoothSlots x f)
    (hD : D.Harmonic) (hG : G.Harmonic) : (D.prod G).Harmonic := by
  rintro x ⟨e,f⟩ v w
  rw [product_tensors D G (hd x e) (hg x f), hD, hG]
  rfl

end Coefficients

end NonlinearBKNMorphism.Products
