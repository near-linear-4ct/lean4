import RimLabels29
import FlatTree0
import DFlat.Flat.SingleStates
import DFlat.Flat.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
namespace DFlat.Flat
noncomputable def out2 : List State := [
  ⟨[5,5,6,5,7,7,6],4153842439872502927686040192618208⟩,
  ⟨[5,5,6,5,7,7,6],4153842438890250699249153988189920⟩,
  ⟨[5,5,6,5,7,7,7],3996589686406691672206957867765472⟩,
  ⟨[5,5,6,5,7,7,7],3996648813684045340379349247659744⟩,
  ⟨[5,5,6,6,6,6,7],3911716531744856427960782797788496⟩,
  ⟨[5,5,6,6,6,6,7],4175387856592328143472097047729488⟩,
  ⟨[5,5,6,6,6,6,7],3910448571659618377214217371407696⟩,
  ⟨[5,5,6,6,6,6,7],3910448571584060513488303048025424⟩,
  ⟨[5,5,6,6,6,6,7],3911716531744856423457183170387536⟩,
  ⟨[5,5,6,6,6,6,7],3911716531744837976713109460872784⟩,
  ⟨[5,5,6,6,6,6,7],4175387856592328138968497420328528⟩,
  ⟨[5,5,6,6,6,6,7],4175387856592309692224423710813776⟩,
  ⟨[5,5,6,6,6,6,7],3910448571659618372710617744039504⟩,
  ⟨[5,5,6,6,6,6,7],3910448571584042062240629711105616⟩,
  ⟨[5,5,6,6,7,5,6],4155105122996556811823931356763616⟩,
  ⟨[5,5,6,6,7,5,6],4153837472396328582422434662995424⟩,
  ⟨[5,5,6,6,7,5,6],4155105122920998948098017033381344⟩,
  ⟨[5,5,6,6,7,5,6],4153837472320770718696520339613152⟩,
  ⟨[5,5,6,6,7,5,6],4155105122996556807320331729395424⟩,
  ⟨[5,5,6,6,7,5,6],4153837472396328577918835035627232⟩,
  ⟨[5,5,6,6,7,5,6],4155105122996538360576258019880672⟩,
  ⟨[5,5,6,6,7,5,6],4153837472396310131174761326112480⟩,
  ⟨[5,5,6,7,5,5,7],4153837486824320327962244864339680⟩,
  ⟨[5,5,6,7,5,5,7],4138625679621360218718999539478096⟩,
  ⟨[5,5,6,7,5,5,7],4138625679621600026391957763648848⟩,
  ⟨[5,5,6,7,5,5,7],4138625679625492289391510479003216⟩,
  ⟨[5,5,6,7,5,5,7],4138625679625197141486331126214224⟩,
  ⟨[5,5,6,7,5,5,7],4138625679625436949159289350380880⟩,
  ⟨[5,5,6,7,5,5,7],3912983872780735385252586359483984⟩,
  ⟨[5,5,6,7,5,5,7],4155105137424327200938456681147984⟩,
  ⟨[5,5,6,7,5,5,7],3912983872780975192925544583654736⟩,
  ⟨[5,5,6,7,5,5,7],4155105137424567008611414905318736⟩,
  ⟨[5,5,6,7,5,5,7],3912983872784867455925097299009104⟩,
  ⟨[5,5,6,7,5,5,7],4155105137428459271610967620673104⟩,
  ⟨[5,5,6,7,5,5,7],3912983872784572308019917946220112⟩,
  ⟨[5,5,6,7,5,5,7],4155105137428164123705788267884112⟩,
  ⟨[5,5,6,7,5,5,7],3912983872784812115692876170386768⟩,
  ⟨[5,5,6,7,5,5,7],4155105137428403931378746492050768⟩,
  ⟨[5,5,6,7,6,5,6],4155105136521174606586037397286624⟩,
  ⟨[5,5,6,7,6,5,6],4153837485920946377184540703518432⟩,
  ⟨[5,5,6,7,6,5,6],4155105137503721982928102954458848⟩,
  ⟨[5,5,6,7,6,5,6],4153837486903493753526606260690656⟩,
  ⟨[5,5,6,7,6,5,6],4155105137503426835022923601669856⟩,
  ⟨[5,5,6,7,6,5,6],4153837486903198605621426907901664⟩,
  ⟨[5,5,6,7,6,5,6],4155105137428108778969967502487008⟩,
  ⟨[5,5,6,7,6,5,6],4153837485921186184857498927689184⟩,
  ⟨[5,5,6,7,6,7,7],3910444857760161070308768263237200⟩,
  ⟨[5,5,6,7,6,7,7],3910444857760400877981726487407952⟩,
  ⟨[5,5,6,7,6,7,7],3910453832829522619756051084398672⟩,
  ⟨[5,5,6,7,6,7,7],3910448881069365478234951497338960⟩,
  ⟨[5,5,6,7,6,7,7],4174116182607632785820082529955408⟩,
  ⟨[5,5,6,7,6,7,7],4174116182607872593493040754126160⟩,
  ⟨[5,5,6,7,6,7,7],4174125157676994335267365351116880⟩]
private theorem block0_2_0 : Stage tree0 (((expand statesGroup2).drop 0).take 48) ((out2.drop 0).take 2) := checkedIndexed [labelChart5565776, labelChart5565777] 0x555555555555500555555555555555555555555555555555 (by decide +kernel)

private theorem block0_2_48 : Stage tree0 (((expand statesGroup2).drop 48).take 48) ((out2.drop 2).take 2) := checkedIndexed [labelChart5565777, labelChart5565778, labelChart5565786, labelChart5565787, labelChart5565857, labelChart5565858] 0x555555555555555556655555555555555555550605555555 (by decide +kernel)

private theorem block0_2_96 : Stage tree0 (((expand statesGroup2).drop 96).take 48) ((out2.drop 4).take 10) := checkedIndexed [labelChart5565858, labelChart5565866, labelChart5566667, labelChart5566668] 0x777777777077707007700777777007707075555555555555 (by decide +kernel)

private theorem block0_2_144 : Stage tree0 (((expand statesGroup2).drop 144).take 48) ((out2.drop 14).take 0) := checkedIndexed [labelChart5566668, labelChart5566677] 0x666666666666666666666666666666666677777777777777 (by decide +kernel)

private theorem block0_2_192 : Stage tree0 (((expand statesGroup2).drop 192).take 48) ((out2.drop 14).take 8) := checkedIndexed [labelChart5566677, labelChart5566678, labelChart5566756, labelChart5566767, labelChart5566776, labelChart5566786] 0x555555555555555555555000055555555555500006666666 (by decide +kernel)

private theorem block0_2_240 : Stage tree0 (((expand statesGroup2).drop 240).take 48) ((out2.drop 22).take 16) := checkedIndexed [labelChart5566786, labelChart5566856, labelChart5567557, labelChart5567558] 0x777777744740700700700700700000044045555555555555 (by decide +kernel)

private theorem block0_2_288 : Stage tree0 (((expand statesGroup2).drop 288).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567558, labelChart5567567, labelChart5567568] 0x444444444444444444444444444444444444444444447777 (by decide +kernel)

private theorem block0_2_336 : Stage tree0 (((expand statesGroup2).drop 336).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567568, labelChart5567576] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_384 : Stage tree0 (((expand statesGroup2).drop 384).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567576, labelChart5567577] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_432 : Stage tree0 (((expand statesGroup2).drop 432).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567577] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_480 : Stage tree0 (((expand statesGroup2).drop 480).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567577, labelChart5567578] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_528 : Stage tree0 (((expand statesGroup2).drop 528).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567578, labelChart5567586] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_576 : Stage tree0 (((expand statesGroup2).drop 576).take 48) ((out2.drop 38).take 0) := checkedIndexed [labelChart5567586, labelChart5567587] 0x444444444444444444444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_624 : Stage tree0 (((expand statesGroup2).drop 624).take 48) ((out2.drop 38).take 8) := checkedIndexed [labelChart5567587, labelChart5567588, labelChart5567656, labelChart5567658, labelChart5567667] 0x474744440044000000444444444444444444444444444444 (by decide +kernel)

private theorem block0_2_672 : Stage tree0 (((expand statesGroup2).drop 672).take 48) ((out2.drop 46).take 6) := checkedIndexed [labelChart5567667, labelChart5567677] 0x444444440044444400644444400646464646444446477444 (by decide +kernel)

private theorem block0_2_720 : Stage tree0 ((expand statesGroup2).drop 720) (out2.drop 52) := checkedIndexed [labelChart5567677, labelChart5567678] 0x6464644466644466644464647064444 (by decide +kernel)

theorem test0_2 : Stage tree0 (expand statesGroup2) out2 := concat (expand statesGroup2) out2 (a:=0) (b:=0) 48 2 block0_2_0 (concat (expand statesGroup2) out2 (a:=48) (b:=2) 48 2 block0_2_48 (concat (expand statesGroup2) out2 (a:=96) (b:=4) 48 10 block0_2_96 (concat (expand statesGroup2) out2 (a:=144) (b:=14) 48 0 block0_2_144 (concat (expand statesGroup2) out2 (a:=192) (b:=14) 48 8 block0_2_192 (concat (expand statesGroup2) out2 (a:=240) (b:=22) 48 16 block0_2_240 (concat (expand statesGroup2) out2 (a:=288) (b:=38) 48 0 block0_2_288 (concat (expand statesGroup2) out2 (a:=336) (b:=38) 48 0 block0_2_336 (concat (expand statesGroup2) out2 (a:=384) (b:=38) 48 0 block0_2_384 (concat (expand statesGroup2) out2 (a:=432) (b:=38) 48 0 block0_2_432 (concat (expand statesGroup2) out2 (a:=480) (b:=38) 48 0 block0_2_480 (concat (expand statesGroup2) out2 (a:=528) (b:=38) 48 0 block0_2_528 (concat (expand statesGroup2) out2 (a:=576) (b:=38) 48 0 block0_2_576 (concat (expand statesGroup2) out2 (a:=624) (b:=38) 48 8 block0_2_624 (concat (expand statesGroup2) out2 (a:=672) (b:=46) 48 6 block0_2_672 (block0_2_720)))))))))))))))
end DFlat.Flat
