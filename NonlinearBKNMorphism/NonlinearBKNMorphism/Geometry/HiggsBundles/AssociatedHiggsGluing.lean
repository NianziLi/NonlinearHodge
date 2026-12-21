import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SimpsonCommonFrames
import NonlinearBKNMorphism.Algebra.LieTheory.OrbitTangentHolomorphy

/-! # Gluing the associated Higgs field in principal frames

In a principal frame the field on an associated fiber is the derivative of
its orbit map, applied to the principal Higgs coefficient. On an overlap the
orbit germ is conjugated and the coefficient changes by the adjoint map.
-/
noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff
namespace NonlinearHodge.PaperGeometry.AssociatedHiggs
universe u
local notation "J(" X ")" => 𝓘(ℂ, ComplexManifold.model X)
variable (S X : ComplexManifold.{u})
variable (L : Type u) [NormedAddCommGroup L] [NormedSpace ℂ L] [Bracket L L]

/-- Local orbit maps and the principal Higgs coefficients, with their
compatibility on overlaps. -/
structure OrbitAtlas where
  projection : ComplexManifold.HolomorphicMap X S
  surj : Function.Surjective projection
  submersive (x) : Function.Surjective (mfderiv J(X) J(S) projection x)
  Index : Type u
  patch : Index → Set X.carrier
  open_patch (j) : IsOpen (patch j)
  cover (x) : ∃ i, x ∈ patch i
  orbit : Index → X.carrier → L → X.carrier
  atZero (j x) (hx : x ∈ patch j) : orbit j x 0 = x
  orbitHol (j x) (hx : x ∈ patch j) : MDifferentiableAt 𝓘(ℂ,L) J(X) (orbit j x) 0
  over (j x) (hx : x ∈ patch j) : projection ∘ orbit j x =ᶠ[𝓝 0] fun _ => projection x
  principal : Index → S.carrier → S.model →L[ℂ] L
  principalHol (j) (O : Set S.carrier) (hO : IsOpen O) (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O) :
    MDifferentiableOn J(S) 𝓘(ℂ,L) (fun s => principal j s (v s)) (O ∩ projection '' patch j)
  principalFlat (j x) (hx : x ∈ patch j) (v w : S.model) :
    ⁅principal j (projection x) v, principal j (projection x) w⁆ = 0
  change (i j : Index) (x : X.carrier) : L → L
  change_zero (i j x) (hi : x ∈ patch i) (hj : x ∈ patch j) : change i j x 0 = 0
  change_hol (i j x) (hi : x ∈ patch i) (hj : x ∈ patch j) :
    DifferentiableAt ℂ (change i j x) 0
  orbit_change (i j x) (hi : x ∈ patch i) (hj : x ∈ patch j) :
    orbit i x =ᶠ[𝓝 0] orbit j x ∘ change i j x
  principal_change (i j x) (hi : x ∈ patch i) (hj : x ∈ patch j) :
    (fderiv ℂ (change i j x) 0).comp (principal i (projection x)) = principal j (projection x)

/-- Compatibility with the bracket follows from local actions in product
frames via `Atlas.ofProductActions`. -/
structure Atlas extends OrbitAtlas S X L where
  orbitJointHol (j x) (hx : x ∈ patch j) :
    ∃ U : Set (L × X.carrier), IsOpen U ∧ (0,x) ∈ U ∧
      ContMDiffOn (𝓘(ℂ,L).prod J(X)) J(X) ⊤ (fun q : L × X.carrier => orbit j q.2 q.1) U
  actionCommute (j) (a b : S.carrier → L) (x) (hx : x ∈ patch j)
    (O : Set S.carrier) (hO : IsOpen O) (hO' : projection x ∈ O)
    (ha : MDifferentiableOn J(S) 𝓘(ℂ,L) a (O ∩ projection '' patch j))
    (hb : MDifferentiableOn J(S) 𝓘(ℂ,L) b (O ∩ projection '' patch j))
    (hzero : ⁅a (projection x), b (projection x)⁆ = 0) :
    VectorField.mlieBracket J(X)
      (fun y => mfderiv 𝓘(ℂ,L) J(X) (orbit j y) 0 (a (projection y)))
      (fun y => mfderiv 𝓘(ℂ,L) J(X) (orbit j y) 0 (b (projection y))) x =
    0

variable {S X L}
/-- The local orbit differential takes holomorphic coefficients to
holomorphic sections of the actual tangent bundle. -/
theorem OrbitAtlas.actionHol (P : OrbitAtlas S X L) (j : P.Index)
    (joint : ∀ x ∈ P.patch j, ∃ U : Set (L × X.carrier), IsOpen U ∧ (0,x) ∈ U ∧
      ContMDiffOn (𝓘(ℂ,L).prod J(X)) J(X) ⊤ (fun q : L × X.carrier => P.orbit j q.2 q.1) U)
    (O : Set S.carrier) (hO : IsOpen O) (a : S.carrier → L)
    (ha : MDifferentiableOn J(S) 𝓘(ℂ,L) a (O ∩ P.projection '' P.patch j)) :
    MDifferentiableOn J(X) J(X).tangent (fun x => (⟨x,
      mfderiv 𝓘(ℂ,L) J(X) (P.orbit j x) 0 (a (P.projection x))⟩ : TangentBundle J(X) X.carrier))
      (P.patch j ∩ P.projection ⁻¹' O) := by
  intro x hx
  obtain ⟨U,hU,hxU,hk⟩ := joint x hx.1
  have hopen := (P.open_patch j).inter (hO.preimage P.projection.holomorphic.continuous)
  have hc := (ha _ ⟨hx.2,x,hx.1,rfl⟩).comp x
    ((P.projection.holomorphic x).mdifferentiableWithinAt (s := P.patch j ∩ P.projection ⁻¹' O))
    (fun y hy => ⟨hy.2,y,hy.1,rfl⟩)
  have he : (fun y => P.orbit j y 0) =ᶠ[𝓝 x] id := by
    filter_upwards [(P.open_patch j).mem_nhds hx.1] with y hy
    exact P.atZero j y hy
  exact (orbit_section_holomorphicAt (fun q : L × X.carrier => P.orbit j q.2 q.1)
    (0 : L) U hU hk id (a ∘ P.projection) x mdifferentiableAt_id
    (hc.mdifferentiableAt (hopen.mem_nhds hx)) hxU he).mdifferentiableWithinAt

variable (P : Atlas S X L)

def localTheta (i : P.Index) (x : X.carrier) : S.model →L[ℂ] X.model :=
  (mfderiv 𝓘(ℂ,L) J(X) (P.orbit i x) 0).comp (P.principal i (P.projection x))

theorem overlap {i j : P.Index} {x} (hi : x ∈ P.patch i) (hj : x ∈ P.patch j) :
    localTheta P i x = localTheta P j x := by
  have h := (P.orbit_change i j x hi hj).mfderiv_eq (I := 𝓘(ℂ,L)) (I' := J(X))
  have hj' : MDifferentiableAt 𝓘(ℂ,L) J(X) (P.orbit j x) (P.change i j x 0) := by
    simpa only [P.change_zero i j x hi hj] using P.orbitHol j x hj
  rw [mfderiv_comp 0 hj' (P.change_hol i j x hi hj).mdifferentiableAt,
    mfderiv_eq_fderiv, P.change_zero i j x hi hj] at h
  unfold localTheta
  rw [← P.principal_change i j x hi hj, h]
  rfl

def theta (x : X.carrier) : S.model →L[ℂ] X.model :=
  localTheta P (P.cover x).choose x

theorem theta_in_frame (i : P.Index) {x} (hi : x ∈ P.patch i) :
    theta P x = localTheta P i x := overlap P (P.cover x).choose_spec hi

theorem theta_in_frame_germ (i : P.Index) {x} (hi : x ∈ P.patch i) :
    theta P =ᶠ[𝓝 x] localTheta P i :=
  by
    filter_upwards [(P.open_patch i).mem_nhds hi] with y hy
    exact theta_in_frame P i hy

/-- Global Higgs object built using the local orbits and the principal
field. No global field, comparison of associated fields, or object map is
an argument. -/
abbrev object : HiggsMorphisms.Object S where
  total := X
  projection := P.projection
  surj := P.surj
  submersive := P.submersive
  theta := theta P
  vertical x b := by
    obtain ⟨i,hi⟩ := P.cover x
    rw [theta_in_frame P i hi]
    have h := (P.over i x hi).mfderiv_eq (I := 𝓘(ℂ,L)) (I' := J(S))
    rw [mfderiv_comp 0 (P.projection.holomorphic _) (P.orbitHol i x hi), mfderiv_const,
      P.atZero i x hi] at h
    exact congrArg (fun A : L →L[ℂ] S.model => A (P.principal i (P.projection x) b)) h
  holomorphic O hO v hv x hx := by
    obtain ⟨i,hi⟩ := P.cover x
    have ho := (P.open_patch i).inter (hO.preimage P.projection.holomorphic.continuous)
    have hl := (P.toOrbitAtlas.actionHol i (P.orbitJointHol i) O hO _ (P.principalHol i O hO v hv) x ⟨hi,hx⟩).mdifferentiableAt
      (ho.mem_nhds ⟨hi,hx⟩)
    apply MDifferentiableAt.mdifferentiableWithinAt
    apply hl.congr_of_eventuallyEq
    filter_upwards [theta_in_frame_germ P i hi] with y hy
    rw [hy]
    rfl
  commutation O hO v w hv hw x hx := by
    obtain ⟨i,hi⟩ := P.cover x
    have germ (a : HiggsMorphisms.Field S) :
        (fun y => theta P y (a (P.projection y))) =ᶠ[𝓝 x]
        fun y => localTheta P i y (a (P.projection y)) :=
      (theta_in_frame_germ P i hi).mono fun y hy => congrArg (fun f : S.model →L[ℂ] X.model => f _) hy
    have h := P.actionCommute i (fun s => P.principal i s (v s)) (fun s => P.principal i s (w s))
      x hi O hO hx (P.principalHol i O hO v hv) (P.principalHol i O hO w hw)
      (P.principalFlat i x hi _ _)
    exact ((germ v).mlieBracket_vectorField_eq (germ w)).trans h

end NonlinearHodge.PaperGeometry.AssociatedHiggs
