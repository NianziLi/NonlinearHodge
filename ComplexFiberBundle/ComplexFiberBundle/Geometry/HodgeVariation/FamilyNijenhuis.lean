import ComplexFiberBundle.Geometry.HodgeVariation.NijenhuisChart

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The base has its standard complex structure, and the vertical structure
may depend on both the base and the fiber coordinates. -/
def productJ (J : B × E → E →L[ℝ] E) (p : B × E) : B × E →L[ℝ] B × E :=
  (Complex.I • ContinuousLinearMap.id ℝ B).prodMap (J p)

theorem productJ_apply (J : B × E → E →L[ℝ] E) (p v : B × E) :
    productJ J p v = (Complex.I • v.1, J p v.2) := rfl

variable {J : B × E → E →L[ℝ] E} {p : B × E}

theorem productJ_contDiffOn {U : Set (B × E)} (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (productJ J) U := by
  let L := ContinuousLinearMap.prodMapL ℝ B B E E
  have h : ContDiffOn ℝ ∞ (fun q => (Complex.I • ContinuousLinearMap.id ℝ B, J q)) U :=
    contDiffOn_const.prodMk hJ
  exact L.contDiff.comp_contDiffOn h

theorem productJ_square (h : ∀ v, J p (J p v) = -v) (v : B × E) :
    productJ J p (productJ J p v) = -v := by
  simp only [productJ_apply, h, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  rfl

theorem productJ_rate (hJ : DifferentiableAt ℝ J p) (v w : B × E) :
    fderiv ℝ (productJ J) p v w = (0, fderiv ℝ J p v w.2) := by
  let L := ContinuousLinearMap.prodMapL ℝ B B E E
  have h := L.hasFDerivAt.comp p
    ((hasFDerivAt_const (Complex.I • ContinuousLinearMap.id ℝ B) p).prodMk hJ.hasFDerivAt)
  exact congrArg (fun T : (B × E) →L[ℝ] ((B × E) →L[ℝ] (B × E)) => T v w) h.fderiv

theorem fiber_rate (hJ : DifferentiableAt ℝ J p) (u w : E) :
    fderiv ℝ (fun y => J (p.1,y)) p.2 u w = fderiv ℝ J p (0,u) w := by
  have h := hJ.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _))
  exact congrArg (fun T : E →L[ℝ] (E →L[ℝ] E) => T u w) h.fderiv

theorem parameter_rate (hJ : DifferentiableAt ℝ J p) (b : B) (w : E) :
    fderiv ℝ (fun x => J (x,p.2)) p.1 b w = fderiv ℝ J p (b,0) w := by
  have h := hJ.hasFDerivAt.comp (f := fun x => (x,p.2)) p.1
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const p.2 p.1))
  exact congrArg (fun T : B →L[ℝ] (E →L[ℝ] E) => T b w) h.fderiv

/-- The horizontal Cauchy–Riemann equation cancels the mixed terms, leaving
only the vertical Nijenhuis tensor. -/
theorem nijenhuis_product (hJ : DifferentiableAt ℝ J p)
    (hf : ∀ v w, nijenhuis (fun y => J (p.1,y)) p.2 v w = 0)
    (hB : ∀ b w, fderiv ℝ J p (Complex.I • b,0) w = J p (fderiv ℝ J p (b,0) w))
    (v w : B × E) : nijenhuis (productJ J) p v w = 0 := by
  have split (b : B) (u w : E) : fderiv ℝ J p (b,u) w =
      fderiv ℝ J p (b,0) w + fderiv ℝ J p (0,u) w := by
    rw [show (b,u) = (b,(0:E)) + ((0:B),u) by simp, map_add, add_apply]
  obtain ⟨a,u⟩ := v
  obtain ⟨b,y⟩ := w
  have hv := hf u y
  simp only [nijenhuis, fiber_rate hJ] at hv
  simp only [nijenhuis, productJ_rate hJ, productJ_apply, Prod.fst_sub, Prod.snd_sub]
  apply Prod.ext
  · simp
  · change fderiv ℝ J p (Complex.I • a, J p u) y -
      fderiv ℝ J p (Complex.I • b, J p y) u +
      J p (fderiv ℝ J p (b,y) u - fderiv ℝ J p (a,u) y) = 0
    rw [split (Complex.I • a) (J p u), split (Complex.I • b) (J p y),
      split b y, split a u, hB, hB]
    simp only [map_sub, map_add] at hv ⊢
    refine Eq.trans ?_ hv
    abel

theorem nijenhuis_product_slice (hJ : DifferentiableAt ℝ J p)
    (hf : ∀ v w, nijenhuis (fun y => J (p.1,y)) p.2 v w = 0)
    (hB : ∀ b w, fderiv ℝ (fun x => J (x,p.2)) p.1 (Complex.I • b) w =
      J p (fderiv ℝ (fun x => J (x,p.2)) p.1 b w))
    (v w : B × E) : nijenhuis (productJ J) p v w = 0 := by
  apply nijenhuis_product hJ hf _ v w
  intro b u
  simpa only [parameter_rate hJ] using hB b u

/-- Pointwise criterion using an actual chart on the given fiber. -/
theorem nijenhuis_family_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hJ : DifferentiableAt ℝ J p) (C : OpenPartialHomeomorph E F)
    (hx : p.2 ∈ C.source)
    (hc : ∀ y ∈ C.source, ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ C.symm (C y) ∧
      ∀ v, fderiv ℝ C y (J (p.1,y) v) = Complex.I • fderiv ℝ C y v)
    (hB : ∀ b w, fderiv ℝ (fun x => J (x,p.2)) p.1 (Complex.I • b) w =
      J p (fderiv ℝ (fun x => J (x,p.2)) p.1 b w))
    (v w : B × E) : nijenhuis (productJ J) p v w = 0 := by
  have hv : DifferentiableAt ℝ (fun y => J (p.1,y)) p.2 :=
    (hJ.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _))).differentiableAt
  exact nijenhuis_product_slice hJ (nijenhuis_of_chart hv C hx hc) hB v w

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
