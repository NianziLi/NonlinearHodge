import ComplexFiberBundle.Geometry.PeriodMaps.PeriodHiggs

/-! # The fiberwise Kähler potential in the rank-one local model -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Fiberwise squared Hodge norm of p, in real components. -/
def fiberPotential (pair : W →L[ℝ] W →L[ℝ] ℝ) (Y : W ≃L[ℝ] W) (x : Coordinates W) : ℝ :=
  pair (Y x.2.1) x.2.1 + pair (Y x.2.2) x.2.2

/-- The real one-form dᶜφ(v) = -dφ(J_A v). -/
def fiberDc (pair : W →L[ℝ] W →L[ℝ] ℝ) (Y : W ≃L[ℝ] W)
    (x v : Coordinates W) : ℝ :=
  -(fderiv ℝ (fiberPotential pair Y) x (structureA Y.toLinearEquiv v))

/-- Fiberwise Kähler form in the (q,p) chart for structure A. -/
def fiberOmegaA (pair : W →L[ℝ] W →L[ℝ] ℝ) (u v : Coordinates W) : ℝ :=
  pair u.2.1 v.1.2 - pair v.2.1 u.1.2 + pair u.2.2 v.1.1 - pair v.2.2 u.1.1

private def px : Coordinates W →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ W W).comp (ContinuousLinearMap.snd ℝ _ _)
private def py : Coordinates W →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ W W).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The coordinate formula for dᶜφ, including its normalization. -/
theorem fiberDc_eq (pair : W →L[ℝ] W →L[ℝ] ℝ) (Y : W ≃L[ℝ] W)
    (symm : ∀ a b, pair a b = pair b a)
    (selfAdj : ∀ a b, pair (Y a) b = pair a (Y b)) (x v : Coordinates W) :
    fiberDc pair Y x v = 2 * (pair x.2.1 v.1.2 + pair x.2.2 v.1.1) := by
  let F := pair.comp (Y.toContinuousLinearMap.comp (px (W := W)))
  let G := pair.comp (Y.toContinuousLinearMap.comp (py (W := W)))
  have hF := (F.hasFDerivAt (x := x)).clm_apply (px.hasFDerivAt (x := x))
  have hG := (G.hasFDerivAt (x := x)).clm_apply (py.hasFDerivAt (x := x))
  unfold fiberDc
  rw [show fderiv ℝ (fiberPotential pair Y) x = _ from (hF.add hG).fderiv]
  change -((pair (Y x.2.1) (-Y.symm v.1.2) + pair (Y (-Y.symm v.1.2)) x.2.1) +
      (pair (Y x.2.2) (-Y.symm v.1.1) + pair (Y (-Y.symm v.1.1)) x.2.2)) = _
  simp only [map_neg, ContinuousLinearMap.neg_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [selfAdj, selfAdj x.2.2, Y.apply_symm_apply, Y.apply_symm_apply,
    symm v.1.2 x.2.1, symm v.1.1 x.2.2]
  ring

/-- On a vector-space chart, the exterior derivative of a one-form on
constant vectors is its antisymmetrized Fréchet derivative. Applied to
the Hodge norm, one half of this form is the fiber Kähler form of J_A. -/
theorem half_ddc_fiberPotential (pair : W →L[ℝ] W →L[ℝ] ℝ) (Y : W ≃L[ℝ] W)
    (symm : ∀ a b, pair a b = pair b a)
    (selfAdj : ∀ a b, pair (Y a) b = pair a (Y b)) (x u v : Coordinates W) :
    (fderiv ℝ (fun z => fiberDc pair Y z v) x u -
      fderiv ℝ (fun z => fiberDc pair Y z u) x v) / 2 = fiberOmegaA pair u v := by
  have rate (v w : Coordinates W) :
      fderiv ℝ (fun z => fiberDc pair Y z v) x w =
        2 * (pair w.2.1 v.1.2 + pair w.2.2 v.1.1) := by
    let H := (2 : ℝ) • ((pair.flip v.1.2).comp px + (pair.flip v.1.1).comp py)
    have h : (fun z => fiberDc pair Y z v) = H := by
      funext z
      exact fiberDc_eq pair Y symm selfAdj z v
    rw [h, H.fderiv]
    rfl
  rw [rate, rate]
  unfold fiberOmegaA
  ring

end NonlinearHodge.PaperGeometry.PeriodCoordinates
