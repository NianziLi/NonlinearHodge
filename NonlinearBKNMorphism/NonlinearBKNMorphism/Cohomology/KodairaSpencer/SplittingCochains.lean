import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence
import NonlinearBKNMorphism.Cohomology.Dolbeault.CoverDolbeault
import NonlinearBKNMorphism.Geometry.AtiyahClass.ClassInvariance

/-!
# Cochains of the tangent sequence in Theorem 3.5

The actual differential of the map f defines the vertical space at each point.
On every double overlap the difference of the two horizontal splittings is a
map into this kernel. Inclusion of vertical maps into ambient Hom determines
the regularity submodules used below. The smooth and holomorphic Hom section
spaces and their analytic Dolbeault operator are supplied by the application.
-/

noncomputable section

set_option autoImplicit false

namespace NonlinearHodge.PaperGeometry.SplittingCochains

open TopologicalSpace CoverDolbeault
open scoped Manifold

variable {X S E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {ι : Type*} {f : X → S}

abbrev Ambient (f : X → S) (x : X) :=
  TangentSpace 𝓘(ℂ, B) (f x) →ₗ[ℂ] TangentSpace 𝓘(ℂ, E) x


/-- Inclusion of a vertical-valued Hom section in all tangent-valued Hom sections. -/
def toAmbient (V : Opens X) : Raw (TangentSequence.Coefficient (E := E) (B := B) f) V →ₗ[ℂ] Raw (Ambient (E := E) (B := B) f) V where
  toFun s x := (TangentSequence.projection (E := E) (B := B) f x.val).ker.subtype.comp (s x)
  map_add' _ _ := by ext x v; rfl
  map_smul' _ _ := by ext x v; rfl

/-- A section into the kernel of df is regular when its inclusion in the
ambient Hom bundle is regular. This constructs the submodule on each open. -/
def verticalForms (M : Forms (Ambient (E := E) (B := B) f)) : Forms (TangentSequence.Coefficient (E := E) (B := B) f) where
  regular V := (M.regular V).comap (toAmbient (E := E) (B := B) (f := f) V)
  restrict_mem h _ hs := M.restrict_mem h _ hs

/-- A chartwise family of right inverses to the complex differential, together
with membership in the holomorphic ambient section spaces on those charts. -/
structure LocalSplittings (U : OpenCover X ι) (H : Forms (Ambient (E := E) (B := B) f)) where
  lift : (i : ι) → (x : U.U i) → (TangentSequence.HorizontalLift (E := E) (B := B) f) x.val
  regular : ∀ i, (fun x : U.U i => (lift i x).val) ∈ H.regular (U.U i)

/-- Use exactly the open sets of the adapted atlas in the Čech complex. -/
def atlasCover {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (atlas : TangentSequence.AdaptedAtlas (E := E) (B := B) f V ι) : OpenCover X ι where
  U i := ⟨(atlas.atChart i).chart.source, (atlas.atChart i).chart.open_source⟩
  covers := atlas.covers

/-- These splittings are derivatives of the local inverse chart, holding
vertical coordinates constant. The regularity input says that the resulting
bundle maps are holomorphic in the supplied ambient section model. -/
def atlasSplittings {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (atlas : TangentSequence.AdaptedAtlas (E := E) (B := B) f V ι) {H : Forms (Ambient (E := E) (B := B) f)}
    (hs : ∀ i, (fun x : (atlasCover atlas).U i => (atlas.sigma i x.val x.property).val) ∈
      H.regular ((atlasCover atlas).U i)) :
    LocalSplittings (E := E) (B := B) (f := f) (atlasCover atlas) H where
  lift i x := atlas.sigma i x.val x.property
  regular := hs

/-- The (1,0) horizontal lift of a pure connection. Its smoothness is imposed
on one global section and restricts to every member of the cover. -/
structure SmoothConnection (M : Forms (Ambient (E := E) (B := B) f)) where
  lift : (x : X) → (TangentSequence.HorizontalLift (E := E) (B := B) f) x
  regular : (fun x : (⊤ : Opens X) => (lift x.val).val) ∈ M.regular ⊤

variable {U : OpenCover X ι} {M H : Forms (Ambient (E := E) (B := B) f)}
variable (hHM : ∀ V : Opens X, H.regular V ≤ M.regular V)
variable (σ : LocalSplittings (E := E) (B := B) (f := f) U H)

private theorem difference_inclusion {V : Opens X} (a b : (x : V) → (TangentSequence.HorizontalLift (E := E) (B := B) f) x.val) :
    toAmbient (E := E) (B := B) (f := f) V (fun x => Splittings.difference (a x) (b x)) =
      (fun x => (b x).val) - (fun x => (a x).val) := by
  funext x
  apply LinearMap.ext
  intro v
  rfl

/-- The overlap tensor c_ab = σ_b − σ_a, constructed without a connection. -/
def cocycle : C1 (verticalForms (E := E) (B := B) (f := f) M) U := fun i j =>
  let V := U.U i ⊓ U.U j
  let a (x : V) := σ.lift i ⟨x.val, x.property.1⟩
  let b (x : V) := σ.lift j ⟨x.val, x.property.2⟩
  ⟨fun x => Splittings.difference (a x) (b x), by
    change toAmbient (E := E) (B := B) (f := f) V _ ∈ M.regular V
    rw [difference_inclusion a b]
    apply hHM V
    exact (H.regular V).sub_mem (H.restrict_mem inf_le_right _ (σ.regular j))
      (H.restrict_mem inf_le_left _ (σ.regular i))⟩

/-- Pointwise holomorphic membership of c follows from subtraction and
restriction of the given holomorphic horizontal splittings. -/
theorem cocycle_is_holomorphic (i j : ι) :
    toAmbient (E := E) (B := B) (f := f) (U.U i ⊓ U.U j) ((cocycle hHM σ i j).val) ∈
      H.regular (U.U i ⊓ U.U j) := by
  let V := U.U i ⊓ U.U j
  let a (x : V) := σ.lift i ⟨x.val, x.property.1⟩
  let b (x : V) := σ.lift j ⟨x.val, x.property.2⟩
  change toAmbient (E := E) (B := B) (f := f) V (fun x => Splittings.difference (a x) (b x)) ∈ H.regular V
  rw [difference_inclusion a b]
  exact (H.regular V).sub_mem (H.restrict_mem inf_le_right _ (σ.regular j))
    (H.restrict_mem inf_le_left _ (σ.regular i))

/-- The cocycle identity follows by cancellation on triple overlaps. -/
theorem cocycle_closed :
    delta1 (verticalForms (E := E) (B := B) (f := f) M) U (cocycle hHM σ) = 0 := by
  funext i j k
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (((σ.lift k _).val v - (σ.lift j _).val v) -
    ((σ.lift k _).val v - (σ.lift i _).val v)) +
    ((σ.lift j _).val v - (σ.lift i _).val v) = 0
  abel

variable (n : SmoothConnection (E := E) (B := B) (f := f) M)

/-- The local correction γ_a = ∇^(1,0) − σ_a. -/
def correction : C0 (verticalForms (E := E) (B := B) (f := f) M) U := fun i =>
  ⟨fun x => Splittings.difference (σ.lift i x) (n.lift x.val), by
    change toAmbient (E := E) (B := B) (f := f) (U.U i) _ ∈ M.regular (U.U i)
    rw [difference_inclusion (σ.lift i) (fun x => n.lift x.val)]
    exact (M.regular (U.U i)).sub_mem
      (M.restrict_mem (show U.U i ≤ ⊤ from le_top) _ n.regular)
      (hHM _ (σ.regular i))⟩

theorem delta_correction :
    delta0 (verticalForms (E := E) (B := B) (f := f) M) U (correction hHM σ n) = -cocycle hHM σ := by
  funext i j
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ((n.lift x.val).val v - (σ.lift j _).val v) -
    ((n.lift x.val).val v - (σ.lift i _).val v) =
    -((σ.lift j _).val v - (σ.lift i _).val v)
  abel

variable {G K : X → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
  {Q : Forms G} {T : Forms K}
variable (D : DolbeaultData (verticalForms (E := E) (B := B) (f := f) M) Q T)

/-- The analytic kernel criterion is a statement for every open set and
every regular vertical section whose ambient inclusion is holomorphic. -/
def KillsHolomorphic (H : Forms (Ambient (E := E) (B := B) f)) : Prop :=
  ∀ (V : Opens X) (s : Section (verticalForms (E := E) (B := B) (f := f) M) V),
    toAmbient (E := E) (B := B) (f := f) V s.val ∈ H.regular V → D.d0 V s = 0

theorem cocycle_holomorphic (hol : KillsHolomorphic D H) :
    (bicomplex U D).dbar10 (cocycle hHM σ) = 0 :=
  funext fun i => funext fun j => hol _ _ (cocycle_is_holomorphic hHM σ i j)

/-- The class of the tangent extension on this fixed cover. Both the
representative and its cycle conditions depend only on the holomorphic lifts. -/
def extensionClass (hol : KillsHolomorphic D H) : Extension.H1 (bicomplex U D) :=
  Extension.cechClass _ _ (cocycle_closed hHM σ) (cocycle_holomorphic hHM σ D hol)

/-- Holomorphic chartwise changes of lift do not change the extension class. -/
theorem extensionClass_independent (σ' : LocalSplittings (E := E) (B := B) (f := f) U H)
    (hol : KillsHolomorphic D H) :
    extensionClass hHM σ D hol = extensionClass hHM σ' D hol := by
  let t : C0 (verticalForms (E := E) (B := B) (f := f) M) U := fun i =>
    ⟨fun x => Splittings.difference (σ.lift i x) (σ'.lift i x), by
      change toAmbient (E := E) (B := B) (f := f) (U.U i) _ ∈ M.regular (U.U i)
      rw [difference_inclusion (σ.lift i) (σ'.lift i)]
      exact hHM _ ((H.regular _).sub_mem (σ'.regular i) (σ.regular i))⟩
  apply Extension.cechClass_change _ _ _ _ _ t
  · funext i j
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ((σ'.lift j _).val v - (σ'.lift i _).val v) -
      ((σ.lift j _).val v - (σ.lift i _).val v) =
      ((σ'.lift j _).val v - (σ.lift j _).val v) -
      ((σ'.lift i _).val v - (σ.lift i _).val v)
    abel
  · funext i
    apply hol
    change toAmbient (E := E) (B := B) (f := f) (U.U i)
      (fun x => Splittings.difference (σ.lift i x) (σ'.lift i x)) ∈ H.regular (U.U i)
    rw [difference_inclusion (σ.lift i) (σ'.lift i)]
    exact (H.regular _).sub_mem (σ'.regular i) (σ.regular i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- In degree one the total differential of the correction is (-c,r).
The two quotient classes are defined via their separate representatives. -/
theorem class_eq_curvature (hol : KillsHolomorphic D H) (r : C0 Q U)
    (hr : (bicomplex U D).dbar0 (correction hHM σ n) = r) :
    extensionClass hHM σ D hol = Extension.classOf (bicomplex U D)
      ⟨(0, r), Extension.curvature_cycle (bicomplex U D) (correction hHM σ n)
        (cocycle hHM σ) r (delta_correction hHM σ n) hr (cocycle_holomorphic hHM σ D hol)⟩ :=
  Extension.extension_eq_curvature (bicomplex U D) (correction hHM σ n)
    (cocycle hHM σ) r (delta_correction hHM σ n) hr (cocycle_holomorphic hHM σ D hol)

end NonlinearHodge.PaperGeometry.SplittingCochains
