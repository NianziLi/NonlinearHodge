import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HiggsGerms
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.BasedUniversalCover
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.NonlinearHiggsCorrespondence

/-! Nonlinear Higgs bundles in holomorphic charts or in integrable
Dolbeault coordinates. In a flat sheet the two coefficients are written
as -α^(0,1) and α^(1,0) for a real one-form α. This is only a linear
change of variables. The overlap law is the ordinary adjoint transport
for α, and the integrability test is the vanishing of the nonlinear
pseudo-curvature in every base and fibre chart. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
open Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance (B : KahlerBase.{0}) : MulAction B.Loops B.Paths := B.pathAction

variable (B : KahlerBase.{0})

def center (s : B.S.carrier) := chartAt B.S.model s s

theorem in_chart (s : B.S.carrier) : center B s ∈ (chartAt B.S.model s).target :=
  (chartAt B.S.model s).map_source (mem_chart_source _ _)

structure Sheets where
  lift : B.S.carrier → B.S.model → B.Paths
  germ : ∀ s, LiftGerm Total.point s (center B s) (lift s)

theorem sheets_exist : Nonempty (Sheets B) := by
  choose τ ht using fun s => existsLiftGerm B.pathCover.1 B.pathCover.2 s (in_chart B s)
  exact ⟨τ,ht⟩

theorem Sheets.center_eq (A : Sheets B) (s : B.S.carrier) :
    (A.lift s (center B s)).point = s :=
  (A.germ s).self_of_nhds.2.trans ((chartAt B.S.model s).left_inv (mem_chart_source _ _))

abbrev OneForm (G : ComplexManifold.{0}) :=
  B.S.model → B.S.model →L[ℝ] G.model

variable {B} {G : ComplexManifold.{0}}

def bar (α : OneForm B G) (x u z : B.S.model) : G.model :=
  -coeff01 (α (x+z) u) (α (x+z) (Complex.I • u))

def higgs (α : OneForm B G) (x u z : B.S.model) : G.model :=
  coeff10 (α (x+z) u) (α (x+z) (Complex.I • u))

/-- An operator presentation on a smooth suspension. The germs in
`presents` give genuine forms near the point. They persist under
restriction to smaller neighbourhoods, and the overlap equation uses
the very same deck element as the bundle transition. No harmonic
metric or reduction is part of this definition. -/
structure Operator (B : KahlerBase.{0}) where
  Y : ComplexManifold.{0}
  G : ComplexManifold.{0}
  [group : Group G.carrier]
  [lie : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
  [act : MulAction G.carrier Y.carrier]
  hol : HolomorphicAction G.model Y.model G.carrier Y.carrier
  ρ : B.Loops →* G.carrier
  total : Type
  π : total → B.S.carrier
  point : B.Paths → Y.carrier → total
  overBase : ∀ d y, π (point d y) = d.point
  trivial : ∀ d t, π t = d.point → ∃! y, point d y = t
  deck : ∀ γ : B.Loops, ∀ d y, point (γ • d) (ρ γ • y) = point d y
  presents : B.S.carrier → B.S.model → (B.S.model → B.Paths) → OneForm B G → Prop
  exists_form : ∀ p : B.S.carrier, ∀ x ∈ (chartAt B.S.model p).target,
    ∀ τ, LiftGerm Total.point p x τ → ∃ α, presents p x τ α
  charts : ∀ p x τ α, presents p x τ α →
    x ∈ (chartAt B.S.model p).target ∧ LiftGerm Total.point p x τ ∧
    (∀ᶠ z in 𝓝 x, presents p z τ α) ∧ ContDiffAt ℝ ∞ α x ∧
    ∀ y u v, fiberValue B.S Y
        (inducedFamily B.S G Y y (bar (B:=B) (G:=G) α x))
        (inducedFamily B.S G Y y (higgs (B:=B) (G:=G) α x)) u v = 0
  overlap : ∀ p x τ α, presents p x τ α →
    ∀ q, (chartAt B.S.model p).symm x ∈ (chartAt B.S.model q).source →
    ∀ σ β, presents q (transition p q x) σ β →
      ∃ γ : B.Loops, (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
        ∀ v, α x v = localAd G (ρ γ) (β (transition p q x) (fderiv ℝ (transition p q) x v))

instance (P : Operator B) : Group P.G.carrier := P.group
instance (P : Operator B) : LieGroup 𝓘(ℂ,P.G.model) ∞ P.G.carrier := P.lie
instance (P : Operator B) : MulAction P.G.carrier P.Y.carrier := P.act

namespace Operator

variable (P : Operator B) (A : Sheets B)
    (α : B.S.carrier → OneForm B P.G)

def fiber (t : P.total) : P.Y.carrier :=
  (P.trivial (A.lift (P.π t) (center B (P.π t))) t (A.center_eq B _).symm).exists.choose

theorem fiber_eq (t : P.total) :
    P.point (A.lift (P.π t) (center B (P.π t))) (P.fiber A t) = t :=
  (P.trivial _ t (A.center_eq B _).symm).exists.choose_spec

def fields (s : B.S.carrier) (v : B.S.model) (y : P.Y.carrier) : P.Y.model :=
  actionField P.G P.Y (bar (B:=B) (G:=P.G) (α s) (center B s) v 0) y

def theta (s : B.S.carrier) (v : B.S.model) (y : P.Y.carrier) : P.Y.model :=
  actionField P.G P.Y (higgs (B:=B) (G:=P.G) (α s) (center B s) v 0) y

def testCharts : Coordinates B.S where
  total := P.total
  π := P.π
  E := B.S.model × P.Y.model
  center t := (center B (P.π t),chartAt P.Y.model (P.fiber A t) (P.fiber A t))
  chart t z := P.point (A.lift (P.π t) z.1) ((chartAt P.Y.model (P.fiber A t)).symm z.2)
  centered t := by
    dsimp only
    rw [(chartAt P.Y.model _).left_inv (mem_chart_source _ _)]
    exact P.fiber_eq A t
  J t := dolbeaultGraphComplexStructure (fun v => P.fields α (P.π t) v (P.fiber A t))
  θ t v := (0,P.theta α (P.π t) v (P.fiber A t))

end Operator

/-- Allow all holomorphic submersions with holomorphic commuting Higgs
field, as well as operator presentations satisfying the preceding
pseudo-curvature criterion. The choice of presentation imposes no
restriction on morphisms between any of these objects. -/
inductive Object (B : KahlerBase.{0}) where
  | holomorphic (H : HiggsMorphisms.Object B.S)
  | operators (P : Operator B) (A : Sheets B) (α : B.S.carrier → OneForm B P.G)
      (rep : ∀ s, P.presents s (center B s) (A.lift s) (α s))

def Object.charts : Object B → Coordinates B.S
  | .holomorphic H => classicalCharts H
  | .operators P A α _ => P.testCharts A α

instance : Category.{0} (Object B) := category Object.charts

theorem holomorphic_iff (X Y : HiggsMorphisms.Object B.S)
    (f : X.total.carrier → Y.total.carrier) :
    (∃ F : Object.holomorphic (B:=B) X ⟶ Object.holomorphic Y, Hom.map F = f) ↔
    ∃ F : HiggsMorphisms.Hom X Y, F.map.toFun = f := by
  constructor
  · rintro ⟨F,rfl⟩
    have h x := (classical_test X Y (Hom.map F) x).mp (Hom.holomorphic F x)
    exact ⟨⟨⟨Hom.map F,fun x => (h x).1⟩,Hom.over F,fun x => (h x).2⟩,rfl⟩
  · rintro ⟨F,rfl⟩
    exact ⟨⟨F.map,F.over,fun x => (classical_test X Y F.map x).mpr
      ⟨F.map.holomorphic x,F.intertwines x⟩⟩,rfl⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
