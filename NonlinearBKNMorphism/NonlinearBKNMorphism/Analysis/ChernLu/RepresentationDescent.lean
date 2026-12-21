import NonlinearBKNMorphism.Analysis.ChernLu.RepresentationToledo

/-!
# Toledo bounds from an equivariant map

The initial map may be antiholomorphic. Its analytic regularity follows
after conjugating the finite-dimensional target coordinates, and
smooth descent uses only the canonical local inverse branches.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Schwarz NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff Canonical

universe u v w

namespace Anti

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    {N : Type w} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) 1 N]

theorem smooth {f : M → N} (h : ∀ x, At E F f x) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  intro x
  let c := chartAt E x
  let d := chartAt F (f x)
  let U : F ≃L[ℂ] Model F :=
    (Module.finBasis ℂ F).equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (Module.finrank ℂ F) => ℂ)).symm
  let z := c x
  let φ := d ∘ f ∘ c.symm
  let g := mirrorL F ∘ U ∘ φ
  have ht := near_center (B := E) x
  have hy := (h x).1.continuousAt.tendsto.comp ht
  have hg : ∀ᶠ t in 𝓝 z, DifferentiableAt ℂ g t := by
    filter_upwards [in_target (B := E) x,
      hy.eventually (d.open_source.eventually_mem (mem_chart_source F (f x)))] with t hc hd
    have he := ((h (c.symm t)).comp (symm_hol x hc)).postcomp (chart_hol (f x) hd)
    have hU : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,Model F) U (φ t) :=
      mdifferentiableAt_iff_differentiableAt.mpr U.differentiableAt
    exact (mirror_diff F (he.postcomp hU)).1
  obtain ⟨W,hw,ho,hz⟩ := mem_nhds_iff.mp hg
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ g W from
      fun t h => (show DifferentiableAt ℂ _ _ from hw h).differentiableWithinAt)
  have hr : ContDiffAt ℝ ∞ g z :=
    (show ContDiffAt ℂ ∞ g z from (ha _ hz).contDiffAt).restrict_scalars ℝ
  have hφ : ContDiffAt ℝ ∞ φ z := by
    have he : φ = U.symm ∘ mirrorL F ∘ g := by
      funext t
      simp only [g,Function.comp_apply,mirrorL_apply,mirror_mirror,U.symm_apply_apply]
    rw [he]
    exact (U.symm.contDiff.contDiffAt.restrict_scalars ℝ).comp _
      ((mirrorL F).contDiff.contDiffAt.comp _ hr)
  exact contMDiffAt_iff.mpr ⟨(h x).1.continuousAt,hφ.contDiffWithinAt⟩

end Anti

namespace Representation

variable {K : KahlerBase.{u}} (L : Representation K)

local instance descentUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable (g : Suspension.Equivariant K.PiOne (Canonical.cover K) L.Y)

theorem descent_smooth (hg : ContMDiff 𝓘(ℝ,K.S.model) 𝓘(ℝ,L.Y.model) ∞ g.val) :
    ContMDiff 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model × L.Y.model) ∞ ((suspension L).descend g).val := by
  let A := suspension L
  let C := holCharts L
  intro s
  obtain ⟨p,rfl⟩ := A.onto s
  have hb : ContMDiffAt 𝓘(ℝ,K.S.model) 𝓘(ℝ,K.S.model) ∞ (C.branch p) (A.π p) :=
    PathCover.smooth_branch p
  have h := hb.prodMk ((hg _).comp (A.π p) hb)
  apply ((L.point_smooth (D K) _).comp _ h).congr_of_eventuallyEq
  filter_upwards [C.right p] with t ht
  exact (congrArg (A.descend g).val ht.symm).trans (A.descend_apply g _)

def descended (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
    ∀ p, Anti.At K.S.model L.Y.model g.val p) : SmoothSections L :=
  ⟨((suspension L).descend g).val,descent_smooth L g (by
    rcases hg with h | h
    · exact fun _ => smooth_of_germ (Filter.Eventually.of_forall h)
    · exact Anti.smooth h),((suspension L).descend g).property⟩

theorem lift_descended (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
    ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    (suspension L).lift ⟨(descended L g hg).map,(descended L g hg).right⟩ = g :=
  (suspension L).sectionEquiv.right_inv g

open MeasureTheory

local instance : CompactSpace K.S.carrier := K.compact
local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

variable (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]
    (hn : Module.finrank ℂ K.S.model = 1)
    (J : Anti.Interpolation K.PiOne L.Y)
    {genus : ℕ}
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1))

include hp hd hn hη hvol hb J in
theorem toledo_of_equivariant {r : ℝ} (hr : 0 < r)
    (hc : sectionalBound η hη (1 / (2 * r)))
    (hg : MDifferentiable 𝓘(ℂ,K.S.model) 𝓘(ℂ,L.Y.model) g.val ∨
      ∀ p, Anti.At K.S.model L.Y.model g.val p) :
    ∃! τ : ℝ, (∀ v, number L Ω hΩ η v = τ) ∧ |τ| ≤ r * (2 * genus - 2) := by
  apply common_number L Ω hΩ η hη hp hd hn J hvol hb hr hc (descended L g hg)
  rw [lift_descended L g hg]
  exact hg

end Representation
end NonlinearBKNMorphism.ChernLu.Normal

