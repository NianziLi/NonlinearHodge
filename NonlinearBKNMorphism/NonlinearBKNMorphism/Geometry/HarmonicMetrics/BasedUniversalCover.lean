import NonlinearBKNMorphism.Geometry.FlatBundles.UniversalCoverFromPaths
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSuspensions
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric

noncomputable section
open CategoryTheory Set
open ComplexFiberBundle.Geometry.FlatBundles.PathCover
open NonlinearHodge.PaperGeometry.Suspension (exists_contractible_chart_neighborhood)
namespace NzLean.NonlinearHarmonicMetrics.Definition520.KahlerBase
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
universe u
variable (B : KahlerBase.{u})

abbrev Loops := FundamentalGroup B.S.carrier B.s₀.as
abbrev Paths := Total B.s₀.as

/-- Convert based endomorphisms of the fundamental groupoid to its
automorphisms, with the same convention for multiplication. -/
def basedAut : B.Loops ≃* B.PiOne where
  toFun γ := Aut.of ((Groupoid.isoEquivHom B.s₀ B.s₀).symm (FundamentalGroup.toPath γ))
  invFun a := FundamentalGroup.fromPath a.asIso.hom
  left_inv _ := rfl
  right_inv _ := Aut.ext (Iso.ext rfl)
  map_mul' _ _ := Aut.ext (Iso.ext rfl)

def toPaths : B.Cover ≃ B.Paths where
  toFun p := ⟨p.1.as,p.2⟩
  invFun q := ⟨⟨q.point⟩,q.label⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev pathAction : MulAction B.Loops B.Paths where
  smul γ q := ⟨q.point,(FundamentalGroup.toPath γ).symm.trans q.label⟩
  one_smul q := by
    change (⟨q.point,(Path.Homotopic.Quotient.refl B.s₀.as).symm.trans q.label⟩ : B.Paths) = q
    change (⟨q.point,(Path.Homotopic.Quotient.refl B.s₀.as).trans q.label⟩ : B.Paths) = q
    rw [Path.Homotopic.Quotient.refl_trans]
  mul_smul γ δ q := by
    change (⟨q.point,((FundamentalGroup.toPath δ).trans
        (FundamentalGroup.toPath γ)).symm.trans q.label⟩ : B.Paths) =
      ⟨q.point,(FundamentalGroup.toPath γ).symm.trans
        ((FundamentalGroup.toPath δ).symm.trans q.label)⟩
    have h : ((FundamentalGroup.toPath δ).trans (FundamentalGroup.toPath γ)).symm =
        (FundamentalGroup.toPath γ).symm.trans (FundamentalGroup.toPath δ).symm :=
      congrArg (fun a : B.PiOne => a.asIso.inv) (map_mul B.basedAut γ δ)
    rw [h, Path.Homotopic.Quotient.trans_assoc]

theorem toPaths_deck (γ : B.Loops) (q : B.Cover) :
    let _ := B.pathAction
    B.toPaths (B.deck (B.basedAut γ) q) = γ • B.toPaths q := rfl

theorem pathAction_continuous :
    let _ := B.pathAction
    ContinuousConstSMul B.Loops B.Paths := by
  let _ := B.pathAction
  constructor
  intro γ
  apply continuous_def.mpr
  intro W hW
  apply openCriterion.mpr
  intro a ha
  obtain ⟨U,hU,hx,hu⟩ := openCriterion.mp hW (γ • a) ha
  refine ⟨U,hU,hx,fun b h => hu (γ • b) ?_⟩
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,?_⟩
  change ((FundamentalGroup.toPath γ).symm.trans a.label).trans
    (Path.Homotopic.Quotient.mk c) = (FundamentalGroup.toPath γ).symm.trans b.label
  rw [Path.Homotopic.Quotient.trans_assoc,he]

theorem pathCover :
    IsCoveringMap (Total.point : B.Paths → B.S.carrier) ∧
    Function.Surjective (Total.point : B.Paths → B.S.carrier) := by
  let _ : LocallyPathConnectedSpace B.S.carrier :=
    ChartedSpace.locallyPathConnectedSpace B.S.model B.S.carrier
  let _ : PathConnectedSpace B.S.carrier := pathConnectedSpace_iff_connectedSpace.mpr B.connected
  refine ⟨covering B.s₀.as ?_,fun s =>
    ⟨⟨s,.mk (PathConnectedSpace.somePath B.s₀.as s)⟩,rfl⟩⟩
  intro x
  obtain ⟨U,hx,hU,_,h⟩ := exists_contractible_chart_neighborhood
    (V := B.S.model) x isOpen_univ (mem_univ x)
  let _ : ContractibleSpace U := h
  exact ⟨U,hx,hU,inferInstance⟩

theorem pathsSimplyConnected : SimplyConnectedSpace B.Paths :=
  simplyConnected B.pathCover.1

private theorem doubleSymm {S : Type u} [TopologicalSpace S] {x y : S}
    (p : Path.Homotopic.Quotient x y) : p.symm.symm = p := by
  calc
    _ = p.symm.symm.trans (p.symm.trans p) := by
      rw [Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
    _ = p := by
      rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]

theorem pathDeck :
    let _ := B.pathAction
    ((∀ (γ : B.Loops) (d : B.Paths), (γ • d).point = d.point) ∧
      (∀ a b : B.Paths, b.point = a.point → ∃! γ : B.Loops, γ • a = b)) ∧
    (∃ d₀ : B.Paths, d₀.point = B.s₀.as ∧
      ∀ (c : Path B.s₀.as B.s₀.as) (d : B.Paths),
        (∃ l : Path d₀ d, ∀ t, (l t).point = c t) ↔
          d = (FundamentalGroup.fromPath (X := B.S.carrier) (x := B.s₀.as) ⟦c⟧)⁻¹ • d₀) := by
  let _ := B.pathAction
  refine ⟨⟨fun _ _ => rfl,?_⟩,?_⟩
  · rintro ⟨x,p⟩ ⟨y,q⟩ (e : y = x)
    subst y
    let γ : B.Loops := FundamentalGroup.fromPath (q.trans p.symm).symm
    have h : γ • (⟨x,p⟩ : B.Paths) = ⟨x,q⟩ := by
      change (⟨x,(q.trans p.symm).symm.symm.trans p⟩ : B.Paths) = ⟨x,q⟩
      rw [doubleSymm,Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]
    refine ⟨γ,h,?_⟩
    intro δ hδ
    have he := hδ.trans h.symm
    have hh : (FundamentalGroup.toPath δ).symm.trans p =
        (FundamentalGroup.toPath γ).symm.trans p := eq_of_heq (Total.mk.inj he).2
    have eq := congrArg (fun r => r.trans p.symm) hh
    simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at eq
    have es := congrArg Path.Homotopic.Quotient.symm eq
    simp only [doubleSymm] at es
    exact congrArg (FundamentalGroup.fromPath (X := B.S.carrier) (x := B.s₀.as)) es
  · let p := Path.Homotopic.Quotient.refl B.s₀.as
    let o : B.Paths := ⟨B.s₀.as,p⟩
    refine ⟨o,rfl,?_⟩
    intro c d
    let z := tracePath p c
    have he : z 1 = (FundamentalGroup.fromPath (X := B.S.carrier)
        (x := B.s₀.as) ⟦c⟧)⁻¹ • o := by
      change tracePath p c 1 = (⟨B.s₀.as,(Path.Homotopic.Quotient.mk c).symm.symm.trans p⟩ : B.Paths)
      rw [traceEnd, doubleSymm]
      unfold p
      rw [Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl]
    constructor
    · rintro ⟨l,hl⟩
      have eq : (l : _ → B.Paths) = z :=
        B.pathCover.1.eq_of_comp_eq l.continuous (traceContinuous p c) (funext hl) 0
          (l.source.trans (traceStart p c).symm)
      exact l.target.symm.trans ((congrFun eq 1).trans he)
    · intro hd
      exact ⟨⟨⟨z,traceContinuous p c⟩,traceStart p c,he.trans hd.symm⟩,fun _ => rfl⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.KahlerBase
end
