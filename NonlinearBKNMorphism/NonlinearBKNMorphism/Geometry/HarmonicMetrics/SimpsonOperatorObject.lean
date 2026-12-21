import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SimpsonPathReduction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSimpsonNaturality

/-! Construct a nonlinear Higgs pair on the actual path-class
suspension. All local unitary representatives give germs of the same
operator, with the nonlinear pseudo-curvature vanishing on every sheet. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil transition)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
open Siu

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance operatorPaths (B : KahlerBase.{0}) : MulAction B.Loops B.Paths := B.pathAction

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B)

namespace Reduction
variable {X} (R : Reduction X)

abbrev K := stabilizer X R.p R.ωY

def represents (b : B.S.carrier) (x : B.S.model) (τ : B.S.model → B.Paths)
    (α : OneForm B R.p.G) : Prop :=
  x ∈ (chartAt B.S.model b).target ∧ LiftGerm Total.point b x τ ∧
  ∃ a, UnitFrame (B:=B) (G:=R.p.G) R.K R.f x τ a ∧
    α = localAlpha R.p.G R.K R.U R.split a

def Regular : Prop :=
  ∀ x : B.S.model, ∀ a : B.S.model → R.p.G.carrier,
    (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,B.S.model) 𝓘(ℝ,R.p.G.model) ∞ a z) →
    ContDiffAt ℝ ∞ (localAlpha R.p.G R.K R.U R.split a) x

def bundle (hr : R.Regular) : Operator B := by
  let _ := X.analyticAction R.p
  refine
    { Y := X.Y
      G := R.p.G
      hol := X.analyticHolomorphic R.p
      ρ := X.analyticMonodromy R.p
      total := X.Total
      π := fun t => (X.projection t).as
      point := fun d => X.bracket (B.toPaths.symm d)
      overBase := fun _ _ => rfl
      trivial := X.bracket_exists
      deck := X.bracket_deck R.p
      presents := R.represents
      exists_form := ?_
      charts := ?_
      overlap := ?_ }
  · intro b x hx τ ht
    obtain ⟨a,ha⟩ := (R.sheets b x hx τ ht).1
    exact ⟨_,hx,ht,a,ha,rfl⟩
  · rintro b x τ _ ⟨hx,ht,a,ha,rfl⟩
    refine ⟨hx,ht,?_,hr x a ha.1,?_⟩
    · filter_upwards [(chartAt B.S.model b).open_target.eventually_mem hx,
        ht.eventually_nhds,ha.1.eventually_nhds,ha.2.eventually_nhds] with z hz ht' hs he
      exact ⟨hz,ht',a,⟨hs,he⟩,rfl⟩
    · obtain ⟨⟨hb,ht'⟩,_,_,_,_,_,_,_,hv⟩ := ((R.sheets b x hx τ ht).2 a ha).1
      rw [hb,ht'] at hv
      exact hv
  · rintro b x τ _ ⟨hx,ht,a,ha,rfl⟩ c hc σ _ ⟨_,hσ,a₂,h₂,rfl⟩
    exact ((R.sheets b x hx τ ht).2 a ha).2 c hc σ hσ a₂ h₂

variable (A : Sheets B)

def localFrame (s : B.S.carrier) : B.S.model → R.p.G.carrier :=
  (R.sheets s (center B s) (in_chart B s) (A.lift s) (A.germ s)).1.choose

theorem is_frame (s : B.S.carrier) :
    UnitFrame (B:=B) (G:=R.p.G) R.K R.f (center B s) (A.lift s) (R.localFrame A s) :=
  (R.sheets s (center B s) (in_chart B s) (A.lift s) (A.germ s)).1.choose_spec

def form (s : B.S.carrier) : OneForm B R.p.G :=
  localAlpha R.p.G R.K R.U R.split (R.localFrame A s)

def obj (hr : R.Regular) : Object B :=
  .operators (R.bundle hr) A (R.form A) fun s =>
    ⟨in_chart B s,A.germ s,R.localFrame A s,R.is_frame A s,rfl⟩

theorem naturality {Y : ReductiveOfKahlerType B} (T : Reduction Y)
    (hr : R.Regular) (ht : T.Regular) (F : FlatMorphism X Y) (hF : IsAdmissible F)
    (s : B.S.carrier) (v : B.S.model) (y : X.Y.carrier) :
    let dψ : X.Y.model →L[ℂ] Y.Y.model := mfderiv 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) F.ψ y
    dψ ((R.bundle hr).fields (R.form A) s v y) =
      (T.bundle ht).fields (T.form A) s v (F.ψ y) ∧
    dψ ((R.bundle hr).theta (R.form A) s v y) =
      (T.bundle ht).theta (T.form A) s v (F.ψ y) := by
  let _ := B.pathAction_continuous
  let _ := X.analyticAction R.p
  let _ := Y.analyticAction T.p
  have ha := R.is_frame A s
  have hb := T.is_frame A s
  have h := admissible_simpson_in_flat_sheet X Y R.p T.p R.K R.U R.split R.smooth
    T.K T.U T.split T.smooth B.basedAut.toMonoidHom B.pathCover.1 B.pathCover.2
    B.pathDeck.1.1 B.pathDeck.1.2 R.ωS.property R.harmonic R.equivariant
    T.ωS.property T.harmonic T.equivariant (in_chart B s) (A.germ s)
    ha.1.self_of_nhds hb.1.self_of_nhds ha.2 hb.2 R.compact T.compact F hF v y
  obtain ⟨hl,hl'⟩ := localSimpsonIdentification R.p.G R.K R.U R.split (R.localFrame A s) (center B s)
  obtain ⟨hg,hg'⟩ := localSimpsonIdentification T.p.G T.K T.U T.split (T.localFrame A s) (center B s)
  dsimp only at h
  rw [hl,hl',hg,hg'] at h
  exact h

end Reduction
end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
