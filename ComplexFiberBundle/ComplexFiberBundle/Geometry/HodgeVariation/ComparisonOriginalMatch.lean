import ComplexFiberBundle.Geometry.HodgeVariation.RelativeGaugeDescent
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHiggsCharts
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartanAdjoint

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative

variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




/-- The curve coordinates are those of the original family,
restricted to the indicated open set. -/
abbrev actualCurves (s : S) := fun u : ↥(R s).N.domain => curves A genus u.val

abbrev bundles (s : S) :=
  familyAtlas (R s).N ((R s).bundleAtlas ss) (R s).φ (R s).α

abbrev movingCurves (s : S) :=
  familyCharts (R s).N (c s) (R s).φ (R s).α

abbrev Actual (s : S) :=
  Marked.Total (bundles ss R s) (actualCurves R s) (hodgeGroup L) 1

abbrev actualPlots (s : S) :=
  Marked.totalPlots (bundles ss R s) (actualCurves R s) (hodgeGroup L) 1 (R s).M

abbrev Changes := ∀ s, Marked.Rechart.Change (R s).M (actualCurves R s) (movingCurves R c s)

def recode (a : Changes R c) (s : S) : Actual ss R s ≃ (R s).dolbeault ss (c s) :=
  (a s).total (bundles ss R s) (hodgeGroup L) 1

theorem recode_gauge (a : Changes R c) (s : S) (z : Actual ss R s) :
    Same z.2.2.val.val (recode ss R c a s z).2.2.val.val := by
  let f₀ := (a s).classes (ℂ × Coord (LieCharts.ofComplex e L).dim)
    (bundles ss R s z.1 z.2.1) (hodgeGroup L) 1
  change Same z.2.2.val.val (f₀ z.2.2.val.val)
  generalize z.2.2.val.val = x
  refine Quot.inductionOn x ?_
  intro u
  exact ⟨u,(a s).pair _ _ _ _ u,rfl,rfl,gauge.refl u.property.1⟩

abbrev Center (s : S) := {z : Actual ss R s // z.2.1.val = s}

abbrev At (s : S) :=
  Marked.AtBase (bundles ss R s) (actualCurves R s) (hodgeGroup L) 1 ⟨s,(R s).N.mem⟩

def fixedIndex (s : S) : Center ss R s ≃ At ss R s where
  toFun z :=
    let hz : z.val.2.1 = (⟨s,(R s).N.mem⟩ : ↥(R s).N.domain) := Subtype.ext z.property
    show Marked.AtBase (bundles ss R s) (actualCurves R s) (hodgeGroup L) 1 ⟨s,(R s).N.mem⟩ from
    hz ▸ (⟨z.val.1,z.val.2.2⟩ : Marked.AtBase (bundles ss R s) (actualCurves R s)
      (hodgeGroup L) 1 z.val.2.1)
  invFun x := ⟨⟨x.1,⟨s,(R s).N.mem⟩,x.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨δ,u,z⟩,he⟩
    have eq : u = (⟨s,(R s).N.mem⟩ : ↥(R s).N.domain) := Subtype.ext he
    subst u
    rfl
  right_inv _ := rfl

abbrev Total := Σ s, Center ss R s

def SameBundle (s : S) (z : Actual ss R s) (x : Center ss R z.2.1.val) : Prop :=
  Same z.2.2.val.val (fixedIndex ss R z.2.1.val x).2.val.val

def Identified : Prop :=
  ∀ s (z : Actual ss R s), ∃! x, SameBundle ss R s z x

def put (m : Identified ss R) (s : S) (z : Actual ss R s) : Total ss R :=
  ⟨z.2.1.val,Classical.choose (m s z).exists⟩

abbrev naturalTopology (m : Identified ss R) :
    TopologicalSpace (Total ss R) :=
  Gluing.topology (actualPlots ss R) (put ss R m)

variable (a : Changes R c) (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)

def atCenter (s : S) : Center ss R s ≃ (R s).center ss (c s) :=
  (recode ss R c a s).subtypeEquiv (fun _ => Iff.rfl)

def markedHodge (s : S) := (atCenter ss R c a s).symm.trans (H s)


theorem center_isom (s : S) (x : Center ss R s) :
    Same (fixedIndex ss R s x).2.val.val
      (centerFiber ss R c s (atCenter ss R c a s x)).2.val.val := by
  obtain ⟨z,rfl⟩ := (fixedIndex ss R s).symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact recode_gauge ss R c a s ((fixedIndex ss R s).symm z).val

variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (K : Subgroup G) (σ : Cartan L K)


/-- The given correspondence on the single smooth projective curve
at s is characterized by the flat class of the harmonic connection. -/
def FixedHodge : Prop :=
  ∀ s (x : Center ss R s) (y : FiberSpace L (curveCoordinates A) s),
    H s x = y ↔ reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      (fixedIndex ss R s x).2.val.val (flatValue y)

/-- Fixed-curve injectivity for principal bundles over the same
curve, with independent choices of total space and atlas. -/
def FixedInjective : Prop :=
  ∀ s (z : Actual ss R s) (x : Center ss R z.2.1.val)
    (q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f z.2.1.val)),
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      z.2.2.val.val q →
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      (fixedIndex ss R z.2.1.val x).2.val.val q →
    SameBundle ss R s z x

theorem fixed_marked (hh : FixedHodge ss R H K σ) :
    OnEachCurve ss R c (markedHodge ss R c a H) σ.adjoint K := by
  intro s x y
  obtain ⟨x,rfl⟩ := (atCenter ss R c a s).surjective x
  change H s ((atCenter ss R c a s).symm (atCenter ss R c a s x)) = y ↔ _
  rw [Equiv.symm_apply_apply,hh]
  exact (center_isom ss R c a s x).reads_iff _

def onOriginal (s : S) := (recode ss R c a s).trans
  ((R s).comparison ss (c s) (χ s) (markedHodge ss R c a H s))

theorem onOriginal_base (s : S) (z : Actual ss R s) :
    (onOriginal ss R c a H χ s z).val.val.1 = z.2.1.val :=
  over_base (R s).N ((R s).bundleAtlas ss) (c s) (hodgeGroup L) 1 (R s).φ (R s).α
    ((R s).normalized ss (c s) (χ s) (markedHodge ss R c a H s)) (recode ss R c a s z)


def atPoint (s : S) (z : Actual ss R s) : FiberSpace L (curveCoordinates A) z.2.1.val :=
  ⟨(onOriginal ss R c a H χ s z).val,onOriginal_base ss R c a H χ s z⟩

variable (hh : FixedHodge ss R H K σ)
    (hv : CharacterValues ss R c χ σ.adjoint K)
    (hi : FixedInjective ss R K σ)

include hh hv in
theorem projective_reading (s : S) (z : Actual ss R s) :
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      z.2.2.val.val (flatValue (atPoint ss R c a H χ s z)) :=
  ((recode_gauge ss R c a s z).reads_iff _).mpr
    (actual_reading ss R c χ (markedHodge ss R c a H) σ.adjoint K
      (fixed_marked ss R c a H K σ hh) hv s (recode ss R c a s z))

include hh hv hi in
theorem gauge_test (s : S) (z : Actual ss R s) (x : Center ss R z.2.1.val) :
    SameBundle ss R s z x ↔ H z.2.1.val x = atPoint ss R c a H χ s z := by
  have hz := projective_reading ss R c a H χ K σ hh hv s z
  refine Iff.trans ?_ (hh _ _ _).symm
  constructor
  · intro he
    exact (Same.reads_iff he _).mp hz
  · exact hi s z x _ hz

include a hh hv hi in
theorem descent : Identified ss R := by
  intro s z
  let y := atPoint ss R c a H χ s z
  refine ⟨(H z.2.1.val).symm y,?_,?_⟩
  · exact (gauge_test ss R c a H χ K σ hh hv hi s z _).mpr
      ((H z.2.1.val).apply_symm_apply y)
  · intro x hx
    exact (H z.2.1.val).eq_symm_apply.mpr
      ((gauge_test ss R c a H χ K σ hh hv hi s z x).mp hx)

/-- The fiberwise comparison on the actual central preimages. -/
def hodge : Total ss R ≃ DifferentialModuli.SmoothPart L (curveCoordinates A) :=
  (Equiv.sigmaCongrRight H).trans flatSigma.symm

theorem hodge_fiber (s : S) (x : Center ss R s) :
    hodge ss R H ⟨s,x⟩ = (H s x).val := rfl

theorem hodge_over (x : Total ss R) :
    (hodge ss R H x).val.1 = x.1 := (H x.1 x.2).property

theorem hodge_inverse (s : S) (y : FiberSpace L (curveCoordinates A) s) :
    (hodge ss R H).symm y.val = ⟨s,(H s).symm y⟩ := by
  apply (hodge ss R H).injective
  rw [Equiv.apply_symm_apply,hodge_fiber,Equiv.apply_symm_apply]

include hh hv hi in
theorem hodge_restrict (m : Identified ss R) (s : S) (z : Actual ss R s) :
    hodge ss R H (put ss R m s z) = (onOriginal ss R c a H χ s z).val :=
  congrArg Subtype.val ((gauge_test ss R c a H χ K σ hh hv hi s z _).mp
    (Classical.choose_spec (m s z).exists))

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
