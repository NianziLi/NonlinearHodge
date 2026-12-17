import ComplexFiberBundle.Geometry.HodgeVariation.TeichmullerLabel
import ComplexFiberBundle.Geometry.HodgeVariation.BlockMarkedAtlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


open SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open OrbitDefect.Marked

namespace ChartLabel

variable (A : UnifiedDiskPatch.{u,u} o g) {b c : A.R.base} {a k : DirectDiffeo o}


local notation "PL" => SurfaceMarking.Plane

variable {J : S → PL →L[ℝ] PL}

/-- The moving coordinates identify the prescribed endomorphism on
the tangent plane with multiplication by i. -/
def Realizes (b : A.R.base) (a : DirectDiffeo o) (J : S → PL →L[ℝ] PL) : Prop :=
  ∀ i s, s ∈ (d A b a i).source → ∀ v,
    let D := fderiv ℝ (d A b a i ∘ (chartAt PL s).symm) (chartAt PL s s)
    D (J s v) = Complex.I • D v

theorem realizes_reframe (h : Realizes A b a J) :
    RealizesVertical J (reframe A b a) := by
  intro s
  let y := reframe A b a s
  let i := A.P.cover.pick y.val.2
  have hi : s ∈ (d A b a i).source := ⟨mem_univ _,mem_univ _,A.P.cover.pick_mem y.val.2⟩
  exact h i s hi


theorem direct_reframe (b : A.R.base) (a : DirectDiffeo o) :
    DirectMark o (reframe A b a) := by
  have h : DirectMark o (A.R.marking A.m b) := A.toPatch.direct b
  exact h.precomp a

theorem hol_reframe (hb : Realizes A b a J) (hc : Realizes A c k J) :
    HolomorphicMap (lifted A b c a k) :=
  hol_of_vertical (A.R.fiber_analytic b) (A.R.fiber_analytic c) (direct_reframe A b a).smooth
    (direct_reframe A b a).inverse (direct_reframe A c k).smooth
    (realizes_reframe A hb) (realizes_reframe A hc)

variable [CompactSpace S] [T2Space S]

theorem realization_unique (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o))
    (hk : isotopyClass o k = isotopyClass o (MarkedMaps.unitMark o))
    (hb : Realizes A b a J) (hc : Realizes A c k J) : b = c ∧ a = k := by
  have h₁ : MarkedMaps.Respects o (Homeomorph.refl S) (A.R.marking A.m b) (reframe A b a) :=
    ⟨a,ha,fun _ => rfl⟩
  have h₂ : MarkedMaps.Respects o (Homeomorph.refl S) (A.R.marking A.m c) (reframe A c k) :=
    ⟨k,hk,fun _ => rfl⟩
  have hf := hol_reframe A hb hc
  have hbc : b = c := by
    apply parameter_injective A.toPatch hg h2 (MarkedMaps.unitMark o)
    apply Subtype.ext
    exact class_eq.mpr ⟨⟨lifted A b c a k,hf,hol_reframe A hc hb,h₁.symm.trans h₂⟩⟩
  subst c
  refine ⟨rfl,?_⟩
  let m := A.R.marking A.m b
  let _ := m.t2Space
  let _ := m.compactSpace
  have hid := MarkedMaps.unique (A.R.fiber_analytic b) hg h2 m m (lifted A b b a k)
    (Homeomorph.refl _) hf (MarkedMaps.hol_refl _) (h₁.symm.trans h₂) (MarkedMaps.Respects.refl o m)
  have h (s : S) : a.e s = k.e s := by
    have eq := DFunLike.congr_fun hid (reframe A b a s)
    change reframe A b k ((reframe A b a).symm (reframe A b a s)) = reframe A b a s at eq
    rw [(reframe A b a).symm_apply_apply] at eq
    exact m.injective eq.symm
  have ext {r t : DirectDiffeo o} (he : r.e = t.e) : r = t := by
    cases r; cases t; cases he; rfl
  exact ext (Equiv.ext h)

theorem analytic_realizations (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o))
    (hk : isotopyClass o k = isotopyClass o (MarkedMaps.unitMark o))
    (hb : Realizes A b a J) (hc : Realizes A c k J) :
    InCurveCharts.Analytic (d A b a) (d A c k) (Homeomorph.refl S) ∧
    InCurveCharts.Analytic (d A c k) (d A b a) (Homeomorph.refl S) := by
  obtain ⟨rfl,rfl⟩ := realization_unique A hg h2 ha hk hb hc
  have h := ((InCurveCharts.of_relative (A.R.relative A.m) b).pull (motionHomeo a)).1
  exact ⟨h.2,h.2⟩

end ChartLabel

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
