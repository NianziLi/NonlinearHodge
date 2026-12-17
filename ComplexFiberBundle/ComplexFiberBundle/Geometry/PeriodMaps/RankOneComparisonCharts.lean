import ComplexFiberBundle.Geometry.PeriodMaps.FamilyPeriodMarkings
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


variable {f : X → S} {s t : S}

structure FiberData (X : Type u) [TopologicalSpace X] where
  a : Anchors X
  b : Mark X
  horizontal : LocalFrames X

theorem fiber_data (family : SmoothProjectiveCurves f) (s : S)
    {g : ℕ} (h : HasGenus (CurveFiber f s) g) : Nonempty (FiberData (CurveFiber f s)) := by
  let P := family.localChart s
  let _ : T2Space (CurveFiber f s) := FiberChart.hausdorff P
  let _ : CompactSpace (CurveFiber f s) := FiberChart.compact P
  let _ : ConnectedSpace (CurveFiber f s) := h.1
  obtain ⟨C,H⟩ := FiberChart.manifold P (family.compatible s s)
  let _ := C
  let _ : IsManifold 𝓘(ℂ, ℂ) ∞ (CurveFiber f s) := H
  obtain ⟨r,⟨b⟩⟩ := curveIntegralHomologyFiniteFree (CurveFiber f s)
  have hloc : HasLocalContractions (CurveFiber f s) := chartedSpace_hasLocalContractions
  obtain ⟨a⟩ := anchors hloc
  exact ⟨⟨a,⟨r,b⟩,localFrames hloc⟩⟩

/-- The standard linear flat bundle and the two nonlinear bundles,
regarded as dependent fibers over the given base. Integral and complex
cohomology are written in the period model, dual to integral H₁. -/
abbrev V (f : X → S) (s : S) := Periods (CurveFiber f s)
abbrev VZ (f : X → S) (s : S) := Lattice (CurveFiber f s)
abbrev Q (f : X → S) (s : S) := Torus (CurveFiber f s)
abbrev DR (f : X → S) (s : S) := DeRham (CurveFiber f s)

namespace ProductMark
variable (D : ProductMark f s)

def linearCoord (u : ↥D.U) (v : V f u.val) : V f s :=
  v.comp (marked (D.homeo u)).toAddMonoidHom
def integralCoord (u : ↥D.U) (m : VZ f u.val) : VZ f s :=
  m.comp (marked (D.homeo u)).toAddMonoidHom
def quotientCoord (u : ↥D.U) (p : Q f u.val) : Q f s :=
  pullTorus (D.homeo u) p
def deRhamCoord (u : ↥D.U) (L : DR f u.val) : DR f s :=
  pullLine (D.homeo u) L

theorem linear_bijective (u : ↥D.U) : Function.Bijective (D.linearCoord u) := by
  let e := marked (D.homeo u)
  let k (v : V f s) := v.comp e.symm.toAddMonoidHom
  have h : Function.LeftInverse k (D.linearCoord u) := by
    intro v
    apply AddMonoidHom.ext
    intro z
    exact congrArg v (e.apply_symm_apply z)
  have h' : Function.RightInverse k (D.linearCoord u) := by
    intro v
    apply AddMonoidHom.ext
    intro z
    exact congrArg v (e.symm_apply_apply z)
  exact ⟨h.injective,h'.surjective⟩

theorem quotient_bijective (u : ↥D.U) : Function.Bijective (D.quotientCoord u) := by
  constructor
  · intro p q h
    have hc := congrArg torusCharacter h
    unfold quotientCoord at hc
    rw [torus_pull,torus_pull] at hc
    apply torusCharacter_inj
    apply AddMonoidHom.ext
    intro z
    obtain ⟨z,rfl⟩ := (marked (D.homeo u)).surjective z
    exact DFunLike.congr_fun hc z
  · intro p
    induction p using Quotient.inductionOn with | h p =>
    obtain ⟨v,rfl⟩ := (D.linear_bijective u).surjective p
    exact ⟨reduce v,rfl⟩

theorem linear_translate (u : ↥D.U) (v : V f u.val) (m : VZ f u.val) :
    D.linearCoord u (v + integral m) = D.linearCoord u v + integral (D.integralCoord u m) :=
  rfl

theorem quotient_linear (u : ↥D.U) (v : V f u.val) :
    D.quotientCoord u (reduce v) = reduce (D.linearCoord u v) := rfl

/-- The de Rham horizontal sections are exactly those with constant
monodromy after the marking. This is the nonabelian Gauss–Manin rule. -/
theorem monodromy_coord (u : ↥D.U) (L : DR f u.val) :
    monodromy (D.deRhamCoord u L) =
      (monodromy L).comp (marked (D.homeo u)).toAddMonoidHom :=
  line_pull _ _

theorem dR_bijective (A : ∀ t, FiberData (CurveFiber f t)) (u : ↥D.U) :
    Function.Bijective (D.deRhamCoord u) := by
  let i := fiberIso (A u.val).a (A u.val).b
  let j := fiberIso (A s).a (A s).b
  have he : D.deRhamCoord u = j ∘ D.quotientCoord u ∘ i.symm := by
    funext L
    obtain ⟨p,rfl⟩ := i.surjective L
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact fiber_natural _ _ _ _ _ p
  rw [he]
  exact j.bijective.comp ((D.quotient_bijective u).comp i.symm.bijective)

variable (B : ProductMark f t)
theorem coord_change (u : S) (h : u ∈ D.U ∩ B.U) (v : V f u) :
    D.linearCoord ⟨u,h.1⟩ v =
      (B.linearCoord ⟨u,h.2⟩ v).comp (marked (D.switchMap B u h)).toAddMonoidHom := by
  let m := D.homeo ⟨u,h.1⟩
  let n := B.homeo ⟨u,h.2⟩
  have eq : (cm n).comp (cm (D.switchMap B u h)) = cm m := by
    exact ContinuousMap.ext fun z => n.apply_symm_apply (m z)
  apply AddMonoidHom.ext
  intro z
  change v (homology (cm m) z) =
    v (homology (cm n) (homology (cm (D.switchMap B u h)) z))
  rw [←homology_comp,eq]

theorem quotient_change (u : S) (h : u ∈ D.U ∩ B.U) (v : Q f u) :
    D.quotientCoord ⟨u,h.1⟩ v =
      pullTorus (D.switchMap B u h) (B.quotientCoord ⟨u,h.2⟩ v) := by
  induction v using Quotient.inductionOn with | h v =>
  exact congrArg reduce (D.coord_change B u h v)

theorem line_change (A : ∀ t, FiberData (CurveFiber f t))
    (u : S) (h : u ∈ D.U ∩ B.U) (L : DR f u) :
    D.deRhamCoord ⟨u,h.1⟩ L =
      pullLine (D.switchMap B u h) (B.deRhamCoord ⟨u,h.2⟩ L) := by
  let iso (x : S) := fiberIso (A x).a (A x).b
  obtain ⟨v,rfl⟩ := (iso u).surjective L
  have hn (C : ProductMark f s) (h' : u ∈ C.U) :
      C.deRhamCoord ⟨u,h'⟩ (iso u v) = iso s (C.quotientCoord ⟨u,h'⟩ v) :=
    fiber_natural _ _ _ _ _ _
  have hn' : B.deRhamCoord ⟨u,h.2⟩ (iso u v) = iso t (B.quotientCoord ⟨u,h.2⟩ v) :=
    fiber_natural _ _ _ _ _ _
  rw [hn,hn',D.quotient_change B u h]
  exact (fiber_natural _ _ _ _ _ _).symm

end ProductMark

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
