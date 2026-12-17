import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFamilySmooth
import Mathlib.Topology.IsLocalHomeomorph
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodMatrixPullback

/-! # Rank-one reconstruction on the actual marked period quotient -/

noncomputable section
open Topology
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ} {E : Type*}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)
local notation "C" => Coordinates R
variable (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)

/-- The vertical derivative of the quotient map in the actual marked
complex coordinates. The base coordinate is held fixed. -/
def quotientVerticalDerivative (b : E) (v : C) : C →L[ℝ] Z × Z :=
  fderiv ℝ (fun w : C => torusCoordinates (familyPeriodUnits X Y (b,w)).2) v

private theorem marked_fiber_differentiable (b : E) (z : C) :
    DifferentiableAt ℝ (fun w : C => torusCoordinates (familyPeriodUnits X Y (b,w)).2) z := by
  let P := (complexPeriodCoordinates.comp
    (periodLinearEquiv (familyYlin Y b) (X b).toLinearMap).toLinearMap).toContinuousLinearMap
  let e := logToQuotientChart (P z)
  have hc : DifferentiableAt ℂ e (P z) :=
    ((logToQuotientChart_biholomorphic (P z)).1 _ (logToQuotientChart_center _)).differentiableAt
      (e.open_source.mem_nhds (logToQuotientChart_center _))
  exact ((hc.hasFDerivAt.restrictScalars ℝ).comp z P.hasFDerivAt).differentiableAt

private theorem quotientVerticalDerivative_translate (b : E) (v : C) (m n : Fin k → ℤ) :
    quotientVerticalDerivative X Y b (v + latticeVector (familyYlin Y b) (X b).toLinearMap m n) =
      quotientVerticalDerivative X Y b v := by
  let a := latticeVector (familyYlin Y b) (X b).toLinearMap m n
  let f (w : C) := torusCoordinates (familyPeriodUnits X Y (b,w)).2
  have h : f ∘ (fun w : C => w + a) = f := by
    funext w
    have h : periodUnits (familyYlin Y b) (X b).toLinearMap (w + a) =
        periodUnits (familyYlin Y b) (X b).toLinearMap w :=
      (periodUnits_eq_iff _ _ _ _).2 ⟨m,n,rfl⟩
    exact congrArg torusCoordinates h
  have d := ((marked_fiber_differentiable X Y b (v + a)).hasFDerivAt.comp v
    ((hasFDerivAt_id v).add_const a)).fderiv
  change fderiv ℝ (f ∘ (fun w : C => w + a)) v =
    (fderiv ℝ f (v + a)).comp (ContinuousLinearMap.id ℝ C) at d
  rw [h,ContinuousLinearMap.comp_id] at d
  exact d.symm

/-- Pushing forward a vertical coefficient depending on the cotangent
momentum gives a well-defined section in the marked quotient chart. -/
def quotientVertical (field : E → R × R → C) :
    Quotient (Setoid.ker (familyPeriodUnits X Y)) → Z × Z :=
  Quotient.lift (fun (z : E × C) => quotientVerticalDerivative X Y z.1 z.2 (field z.1 z.2.2))
    (fun z w eq => by
      obtain ⟨b,v⟩ := z
      obtain ⟨c,u⟩ := w
      obtain ⟨e,m,n,e'⟩ := (familyPeriodUnits_eq_iff X Y _ _).1 eq
      change b = c at e
      subst c
      change v = u + latticeVector (familyYlin Y b) (X b).toLinearMap m n at e'
      change quotientVerticalDerivative X Y b v (field b v.2) =
        quotientVerticalDerivative X Y b u (field b u.2)
      rw [e',quotientVerticalDerivative_translate X Y]
      change quotientVerticalDerivative X Y b u (field b (u.2 + 0)) = _
      rw [add_zero])

theorem quotientVertical_apply (field : E → R × R → C) (b : E) (v : C) :
    quotientVertical X Y field (Quotient.mk _ (b,v)) =
      quotientVerticalDerivative X Y b v (field b v.2) := rfl

/-- Combining pairs of real coordinates gives the complex cotangent model. -/
def complexCotangentEquiv : C ≃ₗ[ℝ] Z × Z where
  toLinearMap := complexPeriodCoordinates
  invFun z := (fromComplex z.1,fromComplex z.2)
  left_inv z := by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
    rfl
  right_inv z := Prod.ext (funext fun i => Complex.eta _) (funext fun i => Complex.eta _)

/-- The actual period quotient map is a local homeomorphism on the real
cotangent representatives. -/
theorem markedQuotient_localHomeomorph [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hx : Continuous X) (hy : Continuous Y) :
    IsLocalHomeomorph (Quotient.mk (Setoid.ker (familyPeriodUnits X Y))) := by
  let e (z : E × (Z × Z)) := (z.1,
    ((fun i => periodExp (z.2.1 i)),(fun i => periodExp (z.2.2 i))))
  have he : IsLocalHomeomorph e := by
    intro z
    exact ⟨(OpenPartialHomeomorph.refl E).prod (logToQuotientChart z.2),
      ⟨trivial,logToQuotientChart_center z.2⟩,rfl⟩
  let t := (Homeomorph.refl E).prodCongr
    (complexCotangentEquiv (k := k)).toContinuousLinearEquiv.toHomeomorph
  have hd := he.comp (t.isLocalHomeomorph.comp (familyPeriodHomeomorph X Y hx hy).isLocalHomeomorph)
  apply IsLocalHomeomorph.of_comp (g := markedCoordinates id X Y hx hy) _ _
    continuous_quot_mk
  · exact hd
  · exact (markedCoordinates_openEmbedding id (IsOpenEmbedding.id) X Y hx hy).isLocalHomeomorph

section RealCoordinates

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The total quotient projection in the marked chart. -/
def markedQuotientProjection (z : E × C) : E × (Z × Z) :=
  (z.1,torusCoordinates (familyPeriodUnits X Y z).2)

/-- The descended vertical coefficient is the second component of the
actual differential of the quotient projection. -/
theorem markedQuotientProjection_vertical (b : E) (v a : C)
    (hX : ContDiffAt ℝ ∞ X b) (hY : ContDiffAt ℝ ∞ (fun t => (Y t).val) b) :
    fderiv ℝ (markedQuotientProjection X Y) (b,v) (0,a) =
      (0,quotientVerticalDerivative X Y b v a) := by
  let F (z : E × C) := markedQuotientProjection X Y z
  let f (w : C) := torusCoordinates (familyPeriodUnits X Y (b,w)).2
  have hf := (marked_fiber_differentiable X Y b v).hasFDerivAt
  have hF := ((familyProjection_smoothAt X Y (b,v) hX hY).differentiableAt (by simp)).hasFDerivAt
  have inc : HasFDerivAt (fun w : C => (b,w))
      ((0 : C →L[ℝ] E).prod (ContinuousLinearMap.id ℝ C)) v :=
    (hasFDerivAt_const b v).prodMk (hasFDerivAt_id v)
  have hc := (hF.comp v inc).fderiv
  have hd : HasFDerivAt (fun w : C => (b,f w)) ((0 : C →L[ℝ] E).prod (fderiv ℝ f v)) v :=
    (hasFDerivAt_const b v).prodMk hf
  have h : fderiv ℝ (fun w : C => (b,f w)) v =
      (fderiv ℝ F (b,v)).comp ((0 : C →L[ℝ] E).prod (ContinuousLinearMap.id ℝ C)) := hc
  rw [hd.fderiv] at h
  exact (congrArg (fun D : C →L[ℝ] E × (Z × Z) => D a) h).symm

/-- The lift obtained by keeping the logarithmic periods fixed becomes the
constant-fiber Gauss–Manin lift in the genuine quotient chart. -/
theorem markedQuotient_GaussManin (b u : E) (z : C)
    (hX : ContDiffAt ℝ ∞ X b) (hY : ContDiffAt ℝ ∞ (fun t => (Y t).val) b) :
    let a := fun s : E => familyOfPeriod X Y (s,z)
    fderiv ℝ (markedQuotientProjection X Y) (a b)
      (u,fderiv ℝ (fun s => (a s).2) b u) = (u,0) := by
  let a (s : E) := familyOfPeriod X Y (s,z)
  let F (w : E × C) := markedQuotientProjection X Y w
  have da : DifferentiableAt ℝ a b :=
    ((familyPeriod_smoothAt X Y (b,z) hX hY).2.comp b
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have ba : (a b).1 = b := rfl
  have hF : DifferentiableAt ℝ F (a b) :=
    (familyProjection_smoothAt X Y (a b) (ba.symm ▸ hX) (ba.symm ▸ hY)).differentiableAt (by simp)
  let v := torusCoordinates (periodUnits (familyYlin Y b) (X b).toLinearMap (a b).2)
  have e : F ∘ a = fun s => (id s,v) := by
    funext s
    change (s,torusCoordinates (familyPeriodUnits X Y (a s)).2) = (s,v)
    congr 1
    change torusCoordinates (periodUnits (familyYlin Y s) (X s).toLinearMap
      (ofPeriod (familyYlin Y s) (X s).toLinearMap z)) =
      torusCoordinates (periodUnits (familyYlin Y b) (X b).toLinearMap
        (ofPeriod (familyYlin Y b) (X b).toLinearMap z))
    apply congrArg torusCoordinates
    apply Prod.ext <;> funext i <;> apply Units.ext
    · change periodExp (complexCoordinate (period _ _ (ofPeriod _ _ z)).1 i) =
        periodExp (complexCoordinate (period _ _ (ofPeriod _ _ z)).1 i)
      rw [period_ofPeriod,period_ofPeriod]
    · change periodExp (complexCoordinate (period _ _ (ofPeriod _ _ z)).2 i) =
        periodExp (complexCoordinate (period _ _ (ofPeriod _ _ z)).2 i)
      rw [period_ofPeriod,period_ofPeriod]
  have dA : fderiv ℝ a b =
      (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (fun s => (a s).2) b) := by
    have hd := (hasFDerivAt_id b).prodMk (differentiableAt_snd.comp b da).hasFDerivAt
    exact hd.fderiv
  have h := (hF.hasFDerivAt.comp b da.hasFDerivAt).fderiv
  rw [e, dA, ((hasFDerivAt_id b).prodMk (hasFDerivAt_const v b)).fderiv] at h
  exact (congrArg (fun D : E →L[ℝ] E × (Z × Z) => D u) h).symm

end RealCoordinates

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (π : E → MarkedPeriodMatrix k)

/-- The twisted reconstruction identity after applying the actual
quotient derivative, on every point of the marked quotient. -/
theorem markedQuotient_reconstruction
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val)
    (hπ : Differentiable ℂ π) (u : E) :
    quotientVertical X Y (fun b p =>
      -ofPeriod (familyYlin Y b) (X b).toLinearMap
        (pulledSymplecticCorrection π b u (ContinuousLinearEquiv.ofUnit (Y b))
          (-p.1) (X b p.1 - (Y b).val p.2))) =
    fun z => (2 * Real.sqrt 2) • quotientVertical X Y (fun b p =>
      let d := periodMatrixParts ((fderiv ℂ π b) u)
      inversePeriodTwist (ContinuousLinearEquiv.ofUnit (Y b)) (pulledHiggs d.1 d.2 p)) z := by
  funext z
  induction z using Quotient.inductionOn with
  | _ q =>
    obtain ⟨b,v⟩ := q
    let p := v.2
    let Y' := ContinuousLinearEquiv.ofUnit (Y b)
    let s := -p.1
    let t := X b p.1 - Y' p.2
    have h := holomorphicFamily_reconstruction π b u (hπ b) Y' (hy b) s t
    have hp : (-s, -Y'.symm (t + X b s)) = p := by
      apply Prod.ext
      · exact neg_neg p.1
      · change -Y'.symm (X b p.1 - Y' p.2 + X b (-p.1)) = p.2
        rw [map_neg,show X b p.1 - Y' p.2 + -(X b p.1) = -(Y' p.2) by abel,
          map_neg, ContinuousLinearEquiv.symm_apply_apply,neg_neg]
    dsimp only at h
    rw [hx b,hp] at h
    simp only [quotientVertical_apply,← map_smul]
    exact congrArg (quotientVerticalDerivative X Y b v) h

end NonlinearHodge.PaperGeometry.PeriodCoordinates
