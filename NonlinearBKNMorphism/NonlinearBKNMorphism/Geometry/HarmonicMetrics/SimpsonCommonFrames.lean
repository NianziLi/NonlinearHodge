import NonlinearBKNMorphism.Geometry.HarmonicMetrics.PresentedSimpsonFunctor
import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsCoverDescent

/-! # Admissible suspended arrows in common principal Higgs frames -/

noncomputable section
open CategoryTheory Filter
open scoped Manifold Topology
namespace NonlinearHodge.PaperGeometry.AdmissiblePresentations

universe u
variable {Γ E : Type u} [Group Γ] [MulAction Γ E] (R : Groups Γ)
variable {S : ComplexManifold.{u}} (obj : Object R → HiggsMorphisms.Object S)
  (ident : ∀ A, Suspended R E A ≃ (obj A).total.carrier)
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)

/-- The chart map in the associated bundle obtained by extending a common
principal frame through p. Both the point on the deck cover and the change
of gauge can vary holomorphically in the induced complex structure. -/
def chartFromGauge {i : R.Index} (A : Object R) (p : R.G i →* R.G A.i)
    {U : Type u} (lift : U → E) (gauge : U → R.G i) (z : U × A.fiber.carrier) :
    (obj A).total.carrier :=
  ident A (Quotient.mk _ (lift z.1, p (gauge z.1) • z.2))

/-- Admissible equivariance gives the chart square for the actual
suspension map on representatives, including an arbitrary common gauge. -/
theorem chart_square {A B : Object R} (f : A ⟶ B) {i : R.Index}
    (p : R.G i →* R.G A.i) (q : R.G i →* R.G B.i)
    (equivariant : ∀ h y, f.map (p h • y) = q h • f.map y)
    {U : Type u} (lift : U → E) (gauge : U → R.G i) (z : U × A.fiber.carrier) :
    higgsUnderlying R obj ident f (chartFromGauge R obj ident A p lift gauge z) =
      chartFromGauge R obj ident B q lift gauge (z.1,f.map z.2) := by
  unfold higgsUnderlying chartFromGauge
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change ident B (Quotient.mk _ (lift z.1,f.map (p (gauge z.1) • z.2))) = _
  rw [equivariant]

/-- Local geometry supplied by a common principal harmonic reduction:
holomorphic associated trivializations and one common Lie-algebra field.
The arrow and its derivative do not occur in the comparison of fields. -/
structure CommonFrameAt {A B : Object R} (f : A ⟶ B) (x : (obj A).total.carrier) where
  i : R.Index
  p : R.G i →* R.G A.i
  q : R.G i →* R.G B.i
  permitted₁ : R.permitted p
  permitted₂ : R.permitted q
  equivariant (h y) : f.map (p h • y) = q h • f.map y
  patch : ComplexManifold.{u}
  point : patch.carrier
  fiberPoint : A.fiber.carrier
  lift : patch.carrier → E
  gauge : patch.carrier → R.G i
  sourceValue : chartFromGauge R obj ident A p lift gauge (point,fiberPoint) = x
  sourceHol : MDifferentiableAt (J(patch).prod J(A.fiber)) J((obj A).total)
    (chartFromGauge R obj ident A p lift gauge) (point,fiberPoint)
  targetHol : MDifferentiableAt (J(patch).prod J(B.fiber)) J((obj B).total)
    (chartFromGauge R obj ident B q lift gauge) (point,f.map fiberPoint)
  inverseChart : (obj A).total.carrier → patch.carrier × A.fiber.carrier
  inverseValue : inverseChart x = (point,fiberPoint)
  inverseHol : MDifferentiableAt J((obj A).total) (J(patch).prod J(A.fiber)) inverseChart x
  inverseRight : chartFromGauge R obj ident A p lift gauge ∘ inverseChart =ᶠ[𝓝 x] id
  parameters : ComplexManifold.{u}
  origin : parameters.carrier
  groupChart : parameters.carrier → R.G i
  atIdentity : groupChart origin = 1
  orbitHol : MDifferentiableAt J(parameters) J(A.fiber)
    (fun z => p (groupChart z) • fiberPoint) origin
  principalField : S.model → parameters.model
  sourceField (b) : (obj A).theta x b =
    mfderiv J(parameters) J((obj A).total)
      (fun z => chartFromGauge R obj ident A p lift gauge (point,p (groupChart z) • fiberPoint))
       origin (principalField b)
  targetField (b) : (obj B).theta
    (chartFromGauge R obj ident B q lift gauge (point,f.map fiberPoint)) b =
    mfderiv J(parameters) J((obj B).total)
      (fun z => chartFromGauge R obj ident B q lift gauge (point,q (groupChart z) • f.map fiberPoint))
       origin (principalField b)

variable {R obj ident}
theorem CommonFrameAt.holomorphicAt {A B : Object R} {f : A ⟶ B} {x : (obj A).total.carrier}
    (c : CommonFrameAt R obj ident f x) :
    MDifferentiableAt J((obj A).total) J((obj B).total) (higgsUnderlying R obj ident f) x := by
  let m : c.patch.carrier × A.fiber.carrier → c.patch.carrier × B.fiber.carrier :=
    fun z => (z.1, f.map z.2)
  have hm : MDifferentiableAt (J(c.patch).prod J(A.fiber)) (J(c.patch).prod J(B.fiber))
      m (c.point,c.fiberPoint) :=
    mdifferentiableAt_fst.prodMk ((f.map.holomorphic _).comp _ mdifferentiableAt_snd)
  have h := (c.targetHol.comp (c.point,c.fiberPoint) hm).comp_of_eq x c.inverseHol c.inverseValue
  apply h.congr_of_eventuallyEq
  filter_upwards [c.inverseRight] with z hz
  have eq := chart_square R obj ident f c.p c.q c.equivariant c.lift c.gauge (c.inverseChart z)
  exact (congrArg (higgsUnderlying R obj ident f) hz).symm.trans eq

theorem CommonFrameAt.intertwines {A B : Object R} {f : A ⟶ B} {x : (obj A).total.carrier}
    (c : CommonFrameAt R obj ident f x) (b : S.model) :
    mfderiv J((obj A).total) J((obj B).total) (higgsUnderlying R obj ident f) x
      ((obj A).theta x b) = (obj B).theta (higgsUnderlying R obj ident f x) b := by
  let a := fun z => chartFromGauge R obj ident A c.p c.lift c.gauge
    (c.point,c.p (c.groupChart z) • c.fiberPoint)
  let d := fun z => chartFromGauge R obj ident B c.q c.lift c.gauge
    (c.point,c.q (c.groupChart z) • f.map c.fiberPoint)
  have hx : a c.origin = x := by simpa [a,c.atIdentity] using c.sourceValue
  have ha : MDifferentiableAt J(c.parameters) J((obj A).total) a c.origin := by
    apply c.sourceHol.comp_of_eq _ (mdifferentiableAt_const.prodMk c.orbitHol)
    simp [c.atIdentity]
  have he : higgsUnderlying R obj ident f ∘ a = d := by
    funext z
    exact (chart_square R obj ident f c.p c.q c.equivariant c.lift c.gauge _).trans
      (congrArg (fun y => chartFromGauge R obj ident B c.q c.lift c.gauge (c.point,y))
        (c.equivariant (c.groupChart z) c.fiberPoint))
  have hy := chart_square R obj ident f c.p c.q c.equivariant c.lift c.gauge (c.point,c.fiberPoint)
  rw [c.sourceValue] at hy
  erw [hy, c.targetField, c.sourceField]
  exact (mfderiv_comp_apply_of_eq c.origin c.holomorphicAt ha hx (c.principalField b)).symm.trans
    (congrArg (fun w => mfderiv J(c.parameters) J((obj B).total) w c.origin (c.principalField b)) he)

variable (R obj ident)
variable (over : ∀ {A B : Object R} (f : A ⟶ B) x,
  (obj B).projection (higgsUnderlying R obj ident f x) = (obj A).projection x)
  (common : ∀ {A B : Object R} (f : A ⟶ B) x, Nonempty (CommonFrameAt R obj ident f x))

def simpsonFromPrincipalFrames : Object R ⥤ HiggsMorphisms.Object S where
  obj := obj
  map f := {
    map := ⟨higgsUnderlying R obj ident f, fun x => (common f x).some.holomorphicAt⟩
    over := over f
    intertwines := fun x b => (common f x).some.intertwines b }
  map_id A := HiggsMorphisms.Hom.ext fun x =>
    (congrArg (ident A) (suspendedMap_id R A ((ident A).symm x))).trans ((ident A).apply_symm_apply x)
  map_comp f g := HiggsMorphisms.Hom.ext fun x => by
    change higgsUnderlying R obj ident (f ≫ g) x = higgsUnderlying R obj ident g (higgsUnderlying R obj ident f x)
    simp [higgsUnderlying,suspendedMap_comp]

theorem simpsonFromPrincipalFrames_faithful (e : E) (free : ∀ γ : Γ, γ • e = e → γ = 1) :
    (simpsonFromPrincipalFrames R obj ident @over @common).Faithful where
  map_injective {A B} {f g} he := by
    apply suspendedMap_injective R e free
    funext q
    apply (ident B).injective
    have h := congrArg (fun m : HiggsMorphisms.Hom (obj A) (obj B) => m.map (ident A q)) he
    change higgsUnderlying R obj ident f (ident A q) = higgsUnderlying R obj ident g (ident A q) at h
    simpa [higgsUnderlying] using h

end NonlinearHodge.PaperGeometry.AdmissiblePresentations
