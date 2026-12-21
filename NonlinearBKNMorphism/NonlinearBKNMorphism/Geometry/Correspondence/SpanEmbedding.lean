import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy

/-!
# Restriction of projective embeddings to their linear span

A linear projection which is reversed on all the homogeneous representatives
preserves the embedding. This uses only the normalized lifts in each affine
chart, so the representatives themselves need not be continuous.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {I J : Type} [Fintype I] [Fintype J] {Y : ComplexManifold.{u}}
    (c : Coordinates Y I)

section Projection

variable (p : V I →L[ℂ] V J) (q : V J →L[ℂ] V I)

private theorem analytic_project (y : Y.carrier) (U : V J →L[ℂ] ℂ)
    (h : U ((p ∘ c.lift) y) ≠ 0) :
    AnalyticAt ℂ (normalizedChartLift Y.model (p ∘ c.lift) U y) (chartAt Y.model y y) := by
  have eq : normalizedChartLift Y.model (p ∘ c.lift) U y =
      p ∘ normalizedChartLift Y.model c.lift (U.comp p) y := by
    funext t
    simp only [normalizedChartLift, Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul]
  rw [eq]
  exact (p.analyticAt _).comp (c.analytic y (U.comp p) h)

/-- Project the homogeneous coordinates along a linear map admitting a
linear recovery on the image. -/
def project (h : ∀ y, q (p (c.lift y)) = c.lift y) : Coordinates Y J where
  lift := p ∘ c.lift
  nonzero := by
    intro y hy
    apply c.nonzero y
    change p (c.lift y) = 0 at hy
    rw [← h y, hy, map_zero]
  separates := by
    intro y z a he
    apply c.separates y z a
    simpa only [Function.comp_apply, map_smul, h] using congrArg q he
  analytic := c.analytic_project p
  immersion := by
    intro y U hu
    have hi := c.immersion y (U.comp p) hu
    have eq : normalizedChartLift Y.model c.lift (U.comp p) y =
        q ∘ normalizedChartLift Y.model (p ∘ c.lift) U y := by
      funext t
      simp only [normalizedChartLift, Function.comp_apply, ContinuousLinearMap.comp_apply,
        map_smul, h]
    rw [eq, fderiv_comp _ q.differentiableAt (c.analytic_project p y U hu).differentiableAt,
      q.fderiv] at hi
    intro a b hab
    exact hi (congrArg q hab)

end Projection

/-- The linear span of the unnormalized representatives in ordinary
function coordinates. -/
def liftSpan : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range fun y => (c.lift y).ofLp)

theorem mem_liftSpan (y : Y.carrier) : (c.lift y).ofLp ∈ c.liftSpan :=
  Submodule.subset_span ⟨y, rfl⟩

private def euclidean (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) : V I →L[ℂ] V J :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ (J → ℂ)).symm.toLinearMap.comp
    (f.comp (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap))

variable (H : Submodule ℂ (I → ℂ))

/-- Expand the homogeneous coordinates in a finite basis of `H`. -/
def inclusion : (Fin (Module.finrank ℂ H) → ℂ) →ₗ[ℂ] (I → ℂ) :=
  H.subtype.comp (Module.finBasis ℂ H).equivFun.symm.toLinearMap

theorem inclusion_injective : Function.Injective (inclusion H) :=
  Subtype.val_injective.comp (Module.finBasis ℂ H).equivFun.symm.injective

theorem inclusion_mem (v : Fin (Module.finrank ℂ H) → ℂ) : inclusion H v ∈ H :=
  ((Module.finBasis ℂ H).equivFun.symm v).property

theorem inclusion_leftInverse {v : I → ℂ} (hv : v ∈ H) :
    inclusion H ((inclusion H).leftInverse v) = v := by
  let w := (Module.finBasis ℂ H).equivFun ⟨v, hv⟩
  have e : inclusion H w = v :=
    congrArg Subtype.val ((Module.finBasis ℂ H).equivFun.symm_apply_apply ⟨v, hv⟩)
  rw [← e, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (inclusion_injective H))]

/-- Restrict a projective embedding to a projective subspace containing it. -/
def restrictTo (h : ∀ y, (c.lift y).ofLp ∈ H) : Coordinates Y (Fin (Module.finrank ℂ H)) :=
  c.project (euclidean (inclusion H).leftInverse) (euclidean (inclusion H)) fun y =>
    (WithLp.linearEquiv 2 ℂ (I → ℂ)).injective (inclusion_leftInverse H (h y))

theorem inclusion_restrictTo (h : ∀ y, (c.lift y).ofLp ∈ H) (y : Y.carrier) :
    inclusion H ((c.restrictTo H h).lift y).ofLp = (c.lift y).ofLp :=
  inclusion_leftInverse H (h y)

/-- The linearly full embedding in the projective span. -/
def full : Coordinates Y (Fin (Module.finrank ℂ c.liftSpan)) :=
  c.restrictTo c.liftSpan c.mem_liftSpan

theorem inclusion_full (y : Y.carrier) :
    inclusion c.liftSpan (c.full.lift y).ofLp = (c.lift y).ofLp :=
  c.inclusion_restrictTo _ c.mem_liftSpan y

theorem liftSpan_full : c.full.liftSpan = ⊤ := by
  have h : c.liftSpan ≤ c.full.liftSpan.comap (inclusion c.liftSpan).leftInverse := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact c.full.mem_liftSpan y
  apply top_unique
  intro v _
  have hv : (inclusion c.liftSpan).leftInverse (inclusion c.liftSpan v) ∈ c.full.liftSpan :=
    h (inclusion_mem c.liftSpan v)
  rwa [LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (inclusion_injective c.liftSpan))] at hv

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
