import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import NonlinearBKNMorphism.Geometry.Correspondence.RealizedTransport
import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Graphs.AdaptedComplex
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators

/-!
# Adapted coordinates from a smooth realization of the relative complex structure

Pull the complex charts back along the given smooth equivalence.  These
charts preserve the induced endomorphism at every point of their domain.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Bochner SmoothMorphism Coupling.Global
open scoped Manifold ContDiff

attribute [local instance] functorReal functorTower functorManifold functorConnected
  chartsModule chartsTower

set_option maxHeartbeats 1200000

open ComplexCoordinates Sections

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier] {c : Reduction.{0,0} L} (X : Realization c)

local notation "P" => monodromyBundle L
local notation "J(" A ")" => 𝓘(ℂ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "R(" A ")" => 𝓘(ℝ,ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A)))
local notation "U(" A ")" => ComplexManifold.model (HiggsMorphisms.Object.total (Realization.obj A))
local notation "S(" A ")" => ComplexManifold.carrier (HiggsMorphisms.Object.total (Realization.obj A))
local notation "V" => TangentModel L

private def homeo : Domain L ≃ₜ S(X) where
  toEquiv := X.e
  continuous_toFun := X.regular.continuous
  continuous_invFun := X.inverse.continuous

variable (hX : X.Smooth)

private def localChart (p : Domain L) :
    ComplexCoordinates.Chart (inducedJ P c.H).endomorphism U(X) where
  e := X.homeo.toOpenPartialHomeomorph.trans (chartAt U(X) (X.e p))
  forward := by
    intro x hx
    have ht : X.e x ∈ (chartAt U(X) (X.e p)).source := hx.2
    have hc : ContMDiffAt R(X) R(X) ∞ (chartAt U(X) (X.e p)) (X.e x) :=
      contMDiffOn_chart.contMDiffAt ((chartAt U(X) (X.e p)).open_source.mem_nhds ht)
    exact (hc.comp x (hX.1 x)).of_le (by simp)
  inverse := by
    intro y hy
    have ht : y ∈ (chartAt U(X) (X.e p)).target := hy.1
    have hc : ContMDiffAt R(X) R(X) ∞ (chartAt U(X) (X.e p)).symm y :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt U(X) (X.e p)).open_target.mem_nhds ht)
    exact ((hX.2 _).comp y hc).of_le (by simp)
  cr := by
    intro x hx v
    let e := chartAt U(X) (X.e p)
    have ht : X.e x ∈ e.source := hx.2
    have hr := (mdifferentiable_chart (I := R(X)) (X.e p)).mdifferentiableAt ht
    have hc := (mdifferentiable_chart (I := J(X)) (X.e p)).mdifferentiableAt ht
    change realD V U(X) (e ∘ X.e) x ((inducedJ P c.H).J x v) =
      Complex.I • realD V U(X) (e ∘ X.e) x v
    have he : realD V U(X) X.e x ((inducedJ P c.H).J x v) =
        Complex.I • realD V U(X) X.e x v := X.complex x v
    rw [realD_comp x hr (X.regular x)]
    exact (congrArg (realD U(X) U(X) e (X.e x)) he).trans
      (Subfibrations.complexJ_mfderiv hc hr (realD V U(X) X.e x v))

def cover : Cover (inducedJ P c.H).endomorphism U(X) where
  atPoint := X.localChart hX
  mem x := ⟨Set.mem_univ _,mem_chart_source _ (X.e x)⟩

theorem cover_smooth : (X.cover hX).Smooth := by
  intro p x hx
  have ht : X.e x ∈ (chartAt U(X) (X.e p)).source := hx.2
  have hc : ContMDiffAt R(X) R(X) ∞ (chartAt U(X) (X.e p)) (X.e x) :=
    contMDiffOn_chart.contMDiffAt ((chartAt U(X) (X.e p)).open_source.mem_nhds ht)
  exact (hc.comp x (hX.1 x)).contMDiffWithinAt

include X hX in
theorem exists_dolbeault_cover :
    ∃ C : BaseCover (dolbeaultJ P (RealConnection.quotientDbar P c.H)), C.toCover.Smooth := by
  rw [← inducedJ_eq_dolbeault c.H _ (RealConnection.inducesDbar P c.H)]
  obtain ⟨C,hC⟩ := baseCover_exists (X.cover hX)
  exact ⟨C,hC (X.cover_smooth hX)⟩

local notation "B" => K.S.model
local notation "Y" => L.Y.model
local notation "d₀" => RealConnection.quotientDbar P c.H

variable (u : SmoothSection K.S.model L.Y.model (monodromyBundle L).f)

/-- The Dolbeault equation is precisely holomorphicity as a section of
the given complex realization. -/
theorem section_holomorphic_iff :
    (∀ s, dbar P u d₀ s = 0) ↔ MDifferentiable 𝓘(ℂ,B) J(X) (fun s : K.S.carrier => X.e (u.map s)) := by
  rw [dbar_zero_iff_commutes]
  have hd := inducedJ_eq_dolbeault c.H _ (RealConnection.inducesDbar P c.H)
  have hu := X.regular.comp (u.smooth.mdifferentiable (by simp))
  have h (s : K.S.carrier) (b : B) :
      D B U(X) (fun s : K.S.carrier => X.e (u.map s)) s b = X.derivative (u.map s) (du u s b) :=
    DFunLike.congr_fun (mfderiv_comp s (X.regular _) ((u.smooth s).mdifferentiableAt
      (by simp))) b
  have hi (s : K.S.carrier) (b : B) :
      X.derivative (u.map s) (Sections.inducedJ P d₀ (u.map s) (du u s b)) =
        Complex.I • X.derivative (u.map s) (du u s b) := by
    change X.derivative (u.map s) ((dolbeaultJ P d₀).J (u.map s) (du u s b)) = _
    rw [← hd]
    exact X.complex _ _
  constructor
  · intro he s
    apply (complex_iff s (hu s)).mpr
    intro b
    exact (h _ _).trans ((congrArg (X.derivative _) (he s b)).trans
      ((hi s b).trans (congrArg (Complex.I • ·) (h _ _).symm)))
  · intro he s b
    apply X.derivative_injective
    exact (h _ _).symm.trans (((complex_iff s (hu s)).mp (he s) b).trans
      ((congrArg (Complex.I • ·) (h _ _)).trans (hi s b).symm))

open NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Bundle214

private theorem realVertical_zero_iff (x : Domain L) (v : (P).T10 x) :
    (realVertical P x v).val = 0 ↔ v = 0 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := v.property
    have he : realVertical P x v = a := Subtype.ext (by
      change vr v.val = _
      rw [ha]
      rfl)
    rw [he] at h
    have hz : a = 0 := Subtype.ext h
    exact (show v = graph10 P x a from Subtype.ext ha).trans
      ((congrArg (graph10 P x) hz).trans (graph10_zero P x))
  · rintro rfl
    rfl

/-- The original section equations are equivalent to the holomorphic
section condition and the zero Higgs field along it. -/
theorem section_iff :
    IsHiggsSection P u d₀ c.θ ↔ MDifferentiable 𝓘(ℂ,B) J(X) (fun s : K.S.carrier => X.e (u.map s)) ∧
      ∀ (s : K.S.carrier) (v : B), X.obj.theta (X.e (u.map s)) v = 0 := by
  rw [isHiggsSection_iff,section_holomorphic_iff]
  apply and_congr_right'
  have h (s : K.S.carrier) (v : B) :
      X.obj.theta (X.e (u.map s)) v = 0 ↔ higgsRestriction P u c.θ s v = 0 := by
    rw [← realVertical_zero_iff (u.map s) (higgsRestriction P u c.θ s v)]
    have he : X.derivative (u.map s) (realVertical P _ (higgsRestriction P u c.θ s v)).val =
      X.obj.theta (X.e (u.map s)) v := X.field _ _
    exact ⟨fun hz => X.derivative_injective _ (he.trans (hz.trans (map_zero _).symm)),
      fun hz => he.symm.trans ((congrArg (X.derivative _) hz).trans (map_zero _))⟩
  exact ⟨fun hz s v => (h s v).mpr (LinearMap.congr_fun (hz s) v),
    fun hz s => LinearMap.ext (fun v => (h s v).mp (hz s v))⟩

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.Realization
