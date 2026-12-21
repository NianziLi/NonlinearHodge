module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Harmonic

/-!
# Coordinate changes for the linearization

On overlaps `(s,z) ↦ (σ(s), Q(s,z))` the section is given by `z = 0` on
both sides. No linearity of Q in the fiber is assumed. Differentiating
the nonlinear transition laws at the section produces the change of frame
of its vertical tangent, including the derivative of that change of frame
in the connection formula.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProduct

namespace NonlinearBKNMorphism.HarmonicMetric

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {Q R P : FieldCoeff B E} {s t : B}

section Cocycle

omit [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- The transition cocycle differentiates to the cocycle of the linear maps. -/
theorem jet_comp (hq : DifferentiableAt ℂ (fiber Q s) 0)
    (hr : DifferentiableAt ℂ (fiber R t) 0) (hz : Q (s,0) = 0)
    (he : ∀ᶠ z in 𝓝 (0:E), P (s,z) = R (t,Q (s,z))) :
    jet P s = jet R t ∘L jet Q s := by
  have hz' : fiber Q s 0 = 0 := hz
  have h : fiber P s =ᶠ[𝓝 0] fiber R t ∘ fiber Q s := he
  have d : DifferentiableAt ℂ (fiber R t) (fiber Q s 0) := by rwa [hz']
  unfold jet
  rw [h.fderiv_eq, fderiv_comp (0:E) d hq, hz']

theorem jet_id (he : ∀ᶠ z in 𝓝 (0:E), Q (s,z) = z) :
    jet Q s = ContinuousLinearMap.id ℂ E := by
  have h : fiber Q s =ᶠ[𝓝 0] id := he
  exact h.fderiv_eq.trans (hasFDerivAt_id (0:E)).fderiv

theorem jet_inverse (hq : DifferentiableAt ℂ (fiber Q s) 0)
    (hr : DifferentiableAt ℂ (fiber R t) 0)
    (hz : Q (s,0) = 0) (hz' : R (t,0) = 0)
    (hl : ∀ᶠ z in 𝓝 (0:E), R (t,Q (s,z)) = z)
    (hr' : ∀ᶠ z in 𝓝 (0:E), Q (s,R (t,z)) = z) :
    Function.LeftInverse (jet R t) (jet Q s) ∧ Function.RightInverse (jet R t) (jet Q s) := by
  have hi (s : B) : jet (fun p : B × E => p.2) s = ContinuousLinearMap.id ℂ E :=
    jet_id (Eventually.of_forall fun _ => rfl)
  constructor
  · have d := jet_comp (P := fun p => p.2) hq hr hz (hl.mono fun _ h => h.symm)
    rw [hi] at d
    exact fun e => DFunLike.congr_fun d.symm e
  · have d := jet_comp (P := fun p => p.2) hr hq hz' (hr'.mono fun _ h => h.symm)
    rw [hi] at d
    exact fun e => DFunLike.congr_fun d.symm e

end Cocycle

/-- Differentiate the nonlinear transformation of a vertical field. -/
lemma jet_vertical_transform {X Y : FieldCoeff B E} (hQ : Regular Q s)
    (hX : Regular X s) (hY : Regular Y t) (hz : Q (s,0) = 0)
    (hx : X (s,0) = 0) (he : ∀ᶠ z in 𝓝 (0:E), Y (t,Q (s,z)) = act X Q (s,z))
    (e : E) : jet Y t (jet Q s e) = jet Q s (jet X s e) := by
  have eq : fiber Y t ∘ fiber Q s =ᶠ[𝓝 0] fiber (act X Q) s := he
  have dY : DifferentiableAt ℂ (fiber Y t) (fiber Q s 0) := by
    rw [show fiber Q s 0 = 0 from hz]
    exact hY.hol.self_of_nhds
  have d := dY.hasFDerivAt.comp (0:E) hQ.hol.self_of_nhds.hasFDerivAt
  have dr := (d.restrictScalars ℝ).fderiv.symm.trans eq.fderiv_eq
  rw [show fiber Q s 0 = 0 from hz] at dr
  exact (DFunLike.congr_fun dr e).trans (vertical_act hX hQ hx e)

/-- Differentiate the transformation of a horizontal lift. The term
coming from motion of the chart is the derivative of the gauge. -/
lemma jet_connection_transform {X Y : FieldCoeff B E} (hQ : Regular Q s)
    (hX : Regular X s) (hY : Regular Y t) (hz : Q (s,0) = 0)
    (hx : X (s,0) = 0) (v : B)
    (he : ∀ᶠ z in 𝓝 (0:E), Y (t,Q (s,z)) = (base Q v + act X Q) (s,z))
    (e : E) : jet Y t (jet Q s e) =
      derivEnd (jet Q) v s e + jet Q s (jet X s e) := by
  have eq : fiber Y t ∘ fiber Q s =ᶠ[𝓝 0] fiber (base Q v) s + fiber (act X Q) s := he
  have dY : DifferentiableAt ℂ (fiber Y t) (fiber Q s 0) := by
    rw [show fiber Q s 0 = 0 from hz]
    exact hY.hol.self_of_nhds
  have d := dY.hasFDerivAt.comp (0:E) hQ.hol.self_of_nhds.hasFDerivAt
  have dr := (d.restrictScalars ℝ).fderiv.symm.trans eq.fderiv_eq
  have dact : DifferentiableAt ℝ (fiber (act X Q) s) 0 := by
    have da := (d.restrictScalars ℝ).differentiableAt.congr_of_eventuallyEq eq.symm
    simpa using da.sub (diff_base hQ v)
  rw [show fiber Q s 0 = 0 from hz, fderiv_add (diff_base hQ v) dact] at dr
  refine (DFunLike.congr_fun dr e).trans ?_
  rw [add_apply, vertical_base hQ, vertical_act hX hQ hx]

namespace Chart

variable {C D : Chart B E} {σ : B → B}

/-- Transformation laws of the input metric, horizontal lift and two
vertical fields on a fiber germ. -/
structure ChangeAt (C D : Chart B E) (σ : B → B) (Q : FieldCoeff B E) (s : B) : Prop where
  baseHol : DifferentiableAt ℂ σ s
  regular : Regular Q s
  center : Q (s,0) = 0
  metric : ∀ a b,
    D.g (σ s) 0 (fderiv ℝ (fiber Q s) 0 a) (fderiv ℝ (fiber Q s) 0 b) = C.g s 0 a b
  lift : ∀ v, ∀ᶠ z in 𝓝 (0:E),
    D.H (fderiv ℂ σ s v) (σ s, Q (s,z)) = (base Q v + act (C.H v) Q) (s,z)
  theta : ∀ v, ∀ᶠ z in 𝓝 (0:E),
    D.T (fderiv ℂ σ s v) (σ s, Q (s,z)) = act (C.T v) Q (s,z)
  conjugate : ∀ v, ∀ᶠ z in 𝓝 (0:E),
    D.U (fderiv ℂ σ s v) (σ s, Q (s,z)) = act (C.U v) Q (s,z)

lemma ChangeAt.unitary (d : C.ChangeAt D σ Q s)
    (h : C.AdaptedAt s) (h' : D.AdaptedAt (σ s)) (a b : E) :
    inner ℂ (jet Q s a) (jet Q s b) = inner ℂ a b := by
  have e (a b : E) :
      (inner ℂ (jet Q s a) (jet Q s b)).re = (inner ℂ a b).re := by
    have hg := d.metric a b
    rw [h'.unitary, h.unitary, d.regular.hol.self_of_nhds.fderiv_restrictScalars ℝ] at hg
    exact hg
  have hi := e a (Complex.I • b)
  rw [map_smul, inner_smul_right, inner_smul_right, Complex.mul_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, zero_mul, one_mul, one_mul,
    zero_sub, zero_sub, neg_inj] at hi
  exact Complex.ext (e a b) hi

lemma ChangeAt.chern (d : C.ChangeAt D σ Q s)
    (h : C.AdaptedAt s) (h' : D.AdaptedAt (σ s)) (hu : C.HiggsFlatAt s)
    (v : B) (e : E) :
    derivEnd (jet Q) v s e + D.chern (fderiv ℂ σ s v) (σ s) (jet Q s e) =
      jet Q s (C.chern v s e) := by
  have hl := jet_connection_transform d.regular (h.hreg v) (h'.hreg _)
    d.center (hu.zeros v).1 v (d.lift v) e
  simp only [Chart.chern, Pi.neg_apply, lin, neg_apply, hl, map_neg]
  abel

lemma ChangeAt.higgs (d : C.ChangeAt D σ Q s)
    (h : C.AdaptedAt s) (h' : D.AdaptedAt (σ s)) (hu : C.HiggsFlatAt s)
    (v : B) (e : E) :
    D.higgs (fderiv ℂ σ s v) (σ s) (jet Q s e) = jet Q s (C.higgs v s e) :=
  jet_vertical_transform d.regular (h.treg v) (h'.treg _) d.center (hu.higgs v) (d.theta v) e

variable [CompleteSpace E]

lemma ChangeAt.adjoint (d : C.ChangeAt D σ Q s)
    (h : C.AdaptedAt s) (h' : D.AdaptedAt (σ s))
    (hu : C.HiggsFlatAt s) (hu' : D.HiggsFlatAt (σ s)) (v : B) (e : E) :
    ((D.higgs (fderiv ℂ σ s v) (σ s))†) (jet Q s e) = jet Q s (((C.higgs v s)†) e) := by
  rw [← linearized_adjoint h' hu', ← linearized_adjoint h hu]
  exact jet_vertical_transform d.regular (h.ureg v) (h'.ureg _) d.center (hu.zeros v).2
    (d.conjugate v) e

/-- Transformation law for the positive-sign flat connection. -/
theorem ChangeAt.associated (d : C.ChangeAt D σ Q s)
    (h : C.AdaptedAt s) (h' : D.AdaptedAt (σ s))
    (hu : C.HiggsFlatAt s) (hu' : D.HiggsFlatAt (σ s)) (v : B) (e : E) :
    derivEnd (jet Q) v s e + D.associated (fderiv ℂ σ s v) (σ s) (jet Q s e) =
      jet Q s (C.associated v s e) := by
  simp only [Chart.associated, add_apply, map_add, d.higgs h h' hu, d.adjoint h h' hu hu']
  rw [← d.chern h h' hu]
  abel

end Chart

end NonlinearBKNMorphism.HarmonicMetric
